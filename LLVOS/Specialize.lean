module

public import LLVOS.Storage
public import LLVOS.Protocol
public import LLVOS.SSA.Emit
public import LLVOS.Kernel.Emit

public section

/-! A rank-local module is built in memory. Only the launcher converts MPI
    coordinates into a FinSystem node. The adapters are passed as pointers
    to the JIT entry point, with no dependency on host symbol lookup. -/

namespace LLVOS

structure LLVM.Module where
  ir : String
  peakArenaBytes : Nat

namespace LLVM

/-- Archive and source workers use the same typed scalar graph. -/
def kernel (id : Nat) (w : Worker) : String :=
  SSA.kernel id w.scalarGraph w.params w.output

/-- C++ only supplies nonempty spans. The output is disjoint from all
    read loans. A worker reading its old output does so through %dst. -/
private def rangeLoop (name scalarName setup body : String) : String :=
  s!"define internal void @{name}(ptr noalias %out, ptr readonly %in, i64 %count, i64 %start, " ++
    s!"i64 %{scalarName}, ptr readonly %inputs, i64 %packed) " ++ "{\nentry:\n" ++
    setup ++ "  br label %loop\nloop:\n  %i = phi i64 [ 0, %entry ], [ %next, %loop ]\n" ++
    "  %dst = getelementptr i64, ptr %out, i64 %i\n" ++ body ++
    "  %next = add nuw i64 %i, 1\n  %done = icmp eq i64 %next, %count\n" ++
    "  br i1 %done, label %exit, label %loop\nexit:\n  ret void\n}\n\n"

private def indexWord (ty : ScalarType) (name : String) : String :=
  s!"  %{name}fp = uitofp i64 %index to {ty.llvm}\n" ++
  if ty == .f32 then
    s!"  %{name}lo = bitcast float %{name}fp to i32\n  %{name} = zext i32 %{name}lo to i64\n"
  else s!"  %{name} = bitcast double %{name}fp to i64\n"

private def rangeKernel (id : Nat) (w : Worker) : String :=
  let arg := if w.input == .i64 then
      "  %offset = mul i64 %i, %stride\n  %arg = add i64 %start, %offset\n"
    else
      "  %indexed = icmp ne i64 %stride, 0\n  %index = add i64 %start, %i\n" ++
        indexWord w.input "bits" ++ "  %arg = select i1 %indexed, i64 %bits, i64 %start\n"
  rangeLoop s!"range{id}" "stride" "" <| arg ++
    s!"  %value = call i64 @worker{id}(i64 %arg)\n  store i64 %value, ptr %dst\n"

private def neighborSum (ty : ScalarType) : String :=
  if ty == .i64 then "  %sum = add i64 %left, %right\n" else
  let cast := fun x => if ty == .f32 then
      s!"  %{x}32 = trunc i64 %{x} to i32\n  %{x}fp = bitcast i32 %{x}32 to float\n"
    else s!"  %{x}fp = bitcast i64 %{x} to double\n"
  cast "left" ++ cast "right" ++ SSA.fpResult 0 ty s!"fadd {ty.llvm} %leftfp, %rightfp" ++
    (if ty == .f32 then "  %bits = bitcast float %v0 to i32\n  %sum = zext i32 %bits to i64\n"
     else "  %sum = bitcast double %v0 to i64\n")

/-- The boundary and interior adapters use the same argument lowering.
    The former receives two words from the halo exchange. The latter
    loads neighbors directly so LLVM can vectorize the whole span. -/
private def stencilKernel (id : Nat) (s : Stencil) (w : Worker) : String := Id.run do
  let args := s.inputs w
  let mut setup := ""
  let mut body := ""
  if args.contains .neighbors then body := body ++ neighborSum w.output
  if args.contains .output then body := body ++ "  %old = load i64, ptr %dst\n"
  if args.contains .index then body := body ++ "  %index = add i64 %start, %i\n"
  let mut values := #[]
  let mut j := 0
  for arg in args, ty in w.params, i in [:args.size] do
    let v ← match arg with
      | .neighbors => pure "%sum"
      | .left => pure "%left"
      | .right => pure "%right"
      | .output => pure "%old"
      | .uniform _ => pure "%uniform"
      | .literal bits => pure (toString bits)
      | .index => do
        if ty.isFloat then
          body := body ++ indexWord ty s!"index{i}"
          pure s!"%index{i}"
        else pure "%index"
      | .element => do
        setup := setup ++ s!"  %slot{j} = getelementptr ptr, ptr %inputs, i64 {j}\n" ++
          s!"  %base{j} = load ptr, ptr %slot{j}\n" ++
          s!"  %src{j} = getelementptr i64, ptr %base{j}, i64 %packed\n"
        body := body ++ s!"  %ptr{j} = getelementptr i64, ptr %src{j}, i64 %i\n" ++
          s!"  %element{j} = load i64, ptr %ptr{j}\n"
        j := j + 1
        pure s!"%element{j-1}"
    values := values.push ("i64 " ++ v)
  body := body ++ s!"  %value = call i64 @worker{s.worker}({String.intercalate ", " values.toList})\n" ++
    "  store i64 %value, ptr %dst\n"
  let load := if !args.any Element.halo then "" else
    "  %before = add i64 %i, -1\n  %after = add i64 %i, 1\n" ++
    "  %lp = getelementptr i64, ptr %in, i64 %before\n  %rp = getelementptr i64, ptr %in, i64 %after\n" ++
    "  %left = load i64, ptr %lp\n  %right = load i64, ptr %rp\n"
  let edge := if !args.any Element.halo then "" else
    s!"define internal void @edge{id}(ptr noalias %dst, i64 %left, i64 %right, i64 %start, " ++
    "i64 %uniform, ptr readonly %inputs, i64 %packed) {\n  %i = add i64 0, 0\n" ++
    setup ++ body ++ "  ret void\n}\n\n"
  return edge ++ rangeLoop s!"stencil{id}" "uniform" setup (load ++ body)

/-- All floating reductions on a rank share one table. A stage begins
    with its local pair count, including zero for an idle rank. -/
private def pairTable (rounds : Array (Array Protocol.Pair)) : String := Id.run do
  let mut words := #[]
  for stage in rounds do
    words := words.push s!"i64 {stage.size}"
    for pair in stage do
      words := words.push s!"i64 {pair.left}" |>.push s!"i64 {pair.right}"
        |>.push s!"i64 {pair.leftRank}" |>.push s!"i64 {pair.rightRank}"
  let data := String.intercalate ", " words.toList
  return s!"@pairs = private constant [{words.size} x i64] [{data}]\n"

private def table (site : Nat) (rows : List Protocol.Channel) : String :=
  let slot := fun r : Option Nat => r.elim "-1" toString
  let data := rows.map fun row =>
    s!"i64 {row.pid}, i64 {slot row.source}, i64 {slot row.destination}, " ++
      s!"i64 {slot row.recvRank}, i64 {slot row.sendRank}"
  s!"@routes{site} = private constant [{5*rows.length} x i64] [{String.intercalate ", " data}]\n"

def params := "(ptr %ctx, ptr %spawn, ptr %wait, ptr %exchange, ptr %reduce, " ++
  "ptr %print, ptr %release, ptr %memory, ptr %fieldAdd, ptr %broadcast, ptr %control)"

/-- Direct hosts and the JIT use the same entry. A null context is a
    probe, so even a cached object can be checked before the MPI vote. -/
private def entryIR (required : List Nat) : String :=
  let ids := String.intercalate ", " (required.map fun id => s!"i64 {id}")
  s!"@required = private constant [{required.length} x i64] [{ids}]\n" ++
  s!"define i64 @{ABI.entry}(ptr %supports, " ++ (params.drop 1).toString ++ " {\n" ++
  "  %missing = icmp eq ptr %supports, null\n  br i1 %missing, label %reject, label %probe\n" ++
  "reject:\n  ret i64 0\nprobe:\n" ++
  s!"  %ok = call i64 %supports(i64 {ABI.packed}, ptr @required, i64 {required.length})\n" ++
  "  %accepted = icmp eq i64 %ok, 1\n  %run = icmp ne ptr %ctx, null\n" ++
  "  %ready = and i1 %accepted, %run\n  br i1 %ready, label %execute, label %done\nexecute:\n" ++
  "  call void @llvos_execute" ++ params ++ "\n  br label %done\ndone:\n  ret i64 %ok\n}\n"

private def opRequirement (ty : Nat → ScalarType) (op : Protocol.LocalStep) : Nat :=
  let (kind, site) := match op with
    | .spawn i .. => (ABI.operation.spawn, i)
    | .world (.join i ..) => (ABI.operation.wait, i)
    | .exchange i .. => (ABI.operation.exchange, i)
    | .world (.sum i ..) | .fpReduce i .. => (ABI.operation.sum, i)
    | .reduceMax i .. => (ABI.operation.maximum, i)
    | .print i => (ABI.operation.print, i)
    | .release i => (ABI.operation.release, i)
    | .world (.broadcast i ..) => (ABI.operation.broadcast, i)
    | .fieldAdd i .. | .fpField i _ _ _ .add => (ABI.operation.fieldAdd, i)
    | .fpField i _ _ _ .mul => (ABI.operation.fieldMul, i)
    | .memory _ => (ABI.operation.control, 0)
  ABI.requirement kind (ty site).code

structure Parts where
  globals : String
  calls : Array String
  peak : Nat

def chunkSize := 512

def hasDispatch (p : Program) := p.ops.any (· matches .memory (.dispatch ..))

def usesSqrt (p : Program) (ty : ScalarType) :=
  p.workers.any (·.usesSqrt ty) || p.ops.any fun op =>
    if let .memory (.dispatch _ k _) := op then k.graph.usesSqrt ty else false

/-- Use the same projected endpoints, descriptors, worker kernels and
    callback ABI for linear and control-flow code generation. -/
def parts (p : Program) {n : Nat} (r : Fin n)
    (projection : Protocol.Projection) (commands : Array Storage.Command) (controls : List Nat := []) : Parts := Id.run do
  let m := p.layout.size n
  let mut globals := s!"; LLVOS world={n} rank={r.val} nodes={m}\n" ++
    "!llvos.rank = !{!0}\n!0 = !{!\"" ++ toString adapterVersion ++ "\", !\"23.1.7\"}\n"
  let size := projection.steps.length
  let mut calls := #[]
  let mut ranges : List Nat := []
  let mut stencils : Array Stencil := #[]
  if !projection.rounds.isEmpty then globals := globals ++ pairTable projection.rounds
  let localCount := projection.pids.length
  let mut needPids := false
  let mut used : List Nat := []
  let mut required := controls.map fun op => ABI.requirement (ABI.controlBase + op) ABI.scalar.i64
  if !controls.isEmpty || hasDispatch p then
    required := ABI.requirement ABI.operation.control ABI.scalar.i64 :: required
  if hasDispatch p then
    required := ABI.requirement (ABI.controlBase + ABI.control.rejected) ABI.scalar.i64 :: required
  let mut command := 0
  let mut reservations : List (Nat × Nat) := []
  let mut live := 0
  let mut peak := 0
  for op in projection.steps, step in [:size] do
    let mut body := ""
    if let .memory action := op then
      let desc := commands[command]!.args r.val
      let ty := projection.ty (desc[1]?.getD 0)
      let key := ABI.requirement (ABI.memoryBase + desc.headD 0) ty.code
      if !required.contains key then required := key :: required
      if action matches .maximum .. then
        let key := ABI.requirement ABI.operation.maximum ty.code
        if !required.contains key then required := key :: required
      if let .dispatch _ k _ := action then
        for t in k.params.map (·.ty) ++ k.uniform do
          let key := ABI.requirement (ABI.memoryBase + ABI.memory.dispatch) t.code
          if !required.contains key then required := key :: required
    else
      let key := opRequirement projection.ty op
      if !required.contains key then required := key :: required
    match op with
    | .spawn site worker a target =>
      -- One projected PID table for all groups. A single-PID target uses
      -- a one-element subrange on its owner and an empty group elsewhere.
      let (offset, count) := match target with
        | .all => (0, localCount)
        | .one pid =>
          let i := projection.pids.idxOf pid
          (i, if i < localCount then 1 else 0)
      let (kind, value) := match a with
        | .pid => (1, 0)
        | .field src => (2, src)
        | _ => (0, ((a.scalar r.val n 0 m).getD 0).toNat)
      let mut fn := "null"
      let mut members := "null"
      if count > 0 then
        needPids := true
        if !used.contains worker then used := worker :: used
        fn := s!"@worker{worker}"
        members := s!"getelementptr (i64, ptr @pids, i64 {offset})"
      let pooled := p.workers[worker]?.any fun w => w.cost > Worker.inlineLimit
      body := body ++ s!"  call void %spawn(ptr %ctx, i64 {step}, i64 {site}, ptr {fn}, " ++
        s!"ptr {members}, i64 {count}, i64 {kind}, i64 {value}, i64 {pooled.toNat})\n"
    | .exchange site src dir rows =>
      let ptr := if rows.isEmpty then "null" else s!"@routes{site}"
      if !rows.isEmpty then globals := globals ++ table site rows
      body := body ++ s!"  call void %exchange(ptr %ctx, i64 {step}, i64 {site}, i64 {src}, " ++
        s!"i64 {dir.code}, ptr {ptr}, i64 {rows.length}, i64 {(projection.ty src).code})\n"
    | .world (.join site target dest) =>
      body := body ++ s!"  call void %wait(ptr %ctx, i64 {step}, i64 {site}, i64 {target.count m}, " ++
        s!"i64 {if dest.isSome then 0 else 1}, i64 {(projection.ty site).code})\n"
    | .fieldAdd site a b =>
      body := body ++ s!"  call void %fieldAdd(ptr %ctx, i64 {step}, i64 {site}, i64 {a}, i64 {b}, i64 0, i64 0)\n"
    | .fpField site a b ty op =>
      body := body ++ s!"  call void %fieldAdd(ptr %ctx, i64 {step}, i64 {site}, i64 {a}, i64 {b}, " ++
        s!"i64 {ty.code}, i64 {op.code})\n"
    | .world (.broadcast site src root) =>
      needPids := true
      body := body ++ s!"  call void %broadcast(ptr %ctx, i64 {step}, i64 {site}, i64 {src}, " ++
        s!"i64 {root}, i64 {(projection.ty src).code}, ptr @pids, i64 {localCount})\n"
    | .world (.sum site src root) =>
      body := body ++ s!"  call void %reduce(ptr %ctx, i64 {step}, i64 {site}, i64 {src}, " ++
        s!"i64 {root}, i64 0, ptr null, i64 0)\n"
    | .fpReduce site src ty | .reduceMax site src ty =>
      let code := if op matches .reduceMax .. then ty.code + ABI.maximumBase else ty.code
      let ptr := if projection.rounds.isEmpty then "null" else "@pairs"
      body := body ++ s!"  call void %reduce(ptr %ctx, i64 {step}, i64 {site}, i64 {src}, " ++
        s!"i64 {projection.root}, i64 {code}, ptr {ptr}, i64 {projection.rounds.size})\n"
    | .print site =>
      body := body ++ s!"  call void %print(ptr %ctx, i64 {site}, i64 {(projection.ty site).code})\n"
    | .release site => body := body ++ s!"  call void %release(ptr %ctx, i64 {site})\n"
    | .memory action =>
      let cmd := commands[command]!
      match action with
      | .alloc v =>
        let bytes := cmd.reserve r.val
        live := live + bytes
        peak := max peak live
        reservations := (v.region, bytes) :: reservations
      | .free id =>
        live := live - (reservations.lookup id).getD 0
        reservations := reservations.eraseP (·.1 == id)
      | _ => pure ()
      let mut args := cmd.args r.val
      if let some dest := action.readDest? then
        let ty := projection.ty dest
        if action matches .maximum .. then args := args ++ [ty.code + ABI.maximumBase]
        else if ty.isFloat then args := args ++ [ty.code]
      let mut fn := "null"
      let mut rangeFn := "null"
      if let .dispatch first k _ := action then
        globals := globals ++ k.emit first
        rangeFn := s!"@slice{first}"
      if let some k := cmd.worker then
        if !used.contains k then used := k :: used
        if let some w := p.workers[k]? then
          if let some s := action.rangeArgs? then
            let i := stencils.idxOf s
            if i == stencils.size then stencils := stencils.push s
            let inputs := s.inputs w
            let halo := inputs.any Element.halo
            if halo then fn := s!"@edge{i}"
            rangeFn := s!"@stencil{i}"
            if action matches .stencil .. then
              args := args ++ [Stencil.readCount inputs, halo.toNat, (s.uniform?.getD 0).toNat]
          else
            if !ranges.contains k then ranges := k :: ranges
            rangeFn := s!"@range{k}"
          args := args ++ [w.cost, w.input.code]
      let data := String.intercalate ", " (args.map fun x => s!"i64 {x}")
      globals := globals ++ s!"@mem{command} = private constant [{args.length} x i64] [{data}]\n"
      body := body ++ s!"  call void %memory(ptr %ctx, i64 {step}, ptr @mem{command}, " ++
        s!"i64 {args.length}, ptr {fn}, ptr {rangeFn})\n"
      if action matches .dispatch .. then
        body := body ++ s!"  %sliceResult{command} = call i64 %control(ptr %ctx, i64 {ABI.control.rejected}, i64 0, i64 0, ptr null, i64 0)\n" ++
          s!"  %sliceOk{command} = icmp eq i64 %sliceResult{command}, 0\n" ++
          s!"  br i1 %sliceOk{command}, label %sliceNext{command}, label %sliceFailed{command}\n" ++
          s!"sliceFailed{command}:\n  ret void\nsliceNext{command}:\n"
      command := command + 1
    calls := calls.push body
  if needPids then
    let pids := String.intercalate ", " (projection.pids.map fun pid => s!"i64 {pid}")
    globals := globals ++ s!"@pids = private constant [{localCount} x i64] [{pids}]\n"
  for ty in [ScalarType.f32, .f64] do
    if usesSqrt p ty then
      globals := globals ++ s!"declare {ty.llvm} @llvm.sqrt.{ty}({ty.llvm})\n"
  for w in p.workers, i in [:p.workers.size] do
    if used.contains i then globals := globals ++ kernel i w
    if ranges.contains i then globals := globals ++ rangeKernel i w
  for s in stencils, i in [:stencils.size] do
    if let some w := p.workers[s.worker]? then globals := globals ++ stencilKernel i s w
  return ⟨globals ++ entryIR required.reverse, calls, peak⟩

private def lower (checked : CheckedProgram) {n : Nat} (r : Fin n)
    (projection : Protocol.Projection) (commands : Array Storage.Command) : Module := Id.run do
  let result := parts checked.program r projection commands
  let entry := "define internal void @llvos_execute" ++ params ++ " {\n"
  let finish := "  ret void\n}\n"
  -- A failed kernel guard must return directly to the adapter.
  let chunk := if hasDispatch checked.program then max 1 result.calls.size else chunkSize
  let mut calls := entry
  let mut body := if result.calls.size > chunk then "" else entry
  for line in result.calls, step in [:result.calls.size] do
    if result.calls.size > chunk && step % chunk == 0 then
      let name := s!"@part{step / chunk}{params}"
      calls := calls ++ "  call void " ++ name ++ "\n"
      if step != 0 then body := body ++ "  ret void\n}\n\n"
      body := body ++ "define internal void " ++ name ++ " noinline {\n"
    body := body ++ line
  if result.calls.size > chunk then body := body ++ finish ++ calls
  return ⟨result.globals ++ body ++ finish, result.peak⟩

end LLVM

/-- The executable family is lazy. Each rank projects the same bound
    protocol, including World operations for empty fibers. -/
def specialize (p : CheckedProgram) (n : Nat) (domains : Array Nat := #[]) :
    Except String ((FinSystem.flat n).Node → LLVM.Module) := do
  let plan ← Protocol.bind p n
  let (cmds, _) ← Storage.commands p plan.transport domains
  return fun r => LLVM.lower p r (plan.project r) cmds

/-- Every successfully specialized family went through the checked window
    schedule for this very instruction array and launch placement. The
    certificate can be recovered without reasoning about the LLVM string. -/
theorem specialize_certified (p : CheckedProgram) {n : Nat} {domains : Array Nat}
    {modules : (FinSystem.flat n).Node → LLVM.Module}
    (ok : specialize p n domains = .ok modules) :
    ∃ plan : Protocol.Plan (Protocol.system n p.program.layout) n,
      Protocol.bind p n = .ok plan ∧
      ∃ cmds, ∃ s : Window.Schedule plan.transport p.program.ops,
        Storage.commands p plan.transport domains = .ok (cmds, s) ∧
        ∀ r, (plan.project r).steps.map Protocol.Step.erase = p.program.ops.toList := by
  unfold specialize at ok
  cases h : Protocol.bind p n with
  | error => rw [h] at ok; contradiction
  | ok plan =>
    rw [h] at ok
    refine ⟨plan, rfl, ?_⟩
    cases hc : Storage.commands p plan.transport domains with
    | error =>
      change (do
        let (cmds, _) ← Storage.commands p plan.transport domains
        return fun r => LLVM.lower p r (plan.project r) cmds) = Except.ok modules at ok
      rw [hc] at ok
      contradiction
    | ok pair =>
      obtain ⟨cmds, s⟩ := pair
      exact ⟨cmds, s, rfl, Protocol.erase_project p plan h⟩

def emit (p : CheckedProgram) (n rank : Nat) (domains : Array Nat := #[])
    (budget : Option Nat := none) : Except String String := do
  let modules ← specialize p n domains
  if h : rank < n then
    let result := modules ⟨rank, h⟩
    if let some limit := budget then
      if result.peakArenaBytes > limit then
        throw s!"rank {rank} needs {result.peakArenaBytes} arena bytes, limit is {limit}"
    return result.ir
  throw s!"rank {rank} outside MPI world of size {n}"

/-- MPI ranks compare this canonical image before domain discovery. -/
def configureImage (image : String) (placement hostLimit disabled : Option String) : String :=
  let result : Except String CheckedProgram := do
    (← CheckedProgram.decode image).configure placement hostLimit disabled
  match result with
  | .ok p => p.encode
  | .error e => "error: " ++ e

/-- The returned Lean string
    contains either the LLVM module or a diagnostic prefixed with "error: ". -/
def specializeImage (image domains : String) (size rank : UInt32) (budget : UInt64) : String :=
  let result : Except String String := do
    let p ← CheckedProgram.decode image
    let hosts : Array Nat ← Lean.fromJson? (← Lean.Json.parse domains)
    unless p.program.needsDomains == !hosts.isEmpty do throw "inconsistent shared-memory flag"
    emit p size.toNat rank.toNat hosts (some budget.toNat)
  match result with
  | .ok ir => ir
  | .error e => "error: " ++ e

end LLVOS
