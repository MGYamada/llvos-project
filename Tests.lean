import LLVOS

open LLVOS FinSystem

private def ensure (ok : Bool) (description : String) : IO Unit := do
  unless ok do throw (IO.userError s!"test failed: {description}")

private def rejects (res : Except String α) (reason : String) : IO Unit := do
  match res with
  | .ok _ => throw (IO.userError s!"expected rejection: {reason}")
  | .error msg => ensure (msg.contains reason) s!"expected '{reason}' in '{msg}'"

private def testSystems : IO Unit := do
  ensure ((empty.nodes.list ()).isEmpty && (point.edges.list ()).isEmpty) "initial and terminal"
  ensure (((flat 4).edges.list ()).length == 12) "flat edges"
  ensure (((ring 2).edges.list ()).length == 4) "parallel ring ports"
  ensure (((grid 2 3).edges.list ()).length == 14) "grid"
  ensure (((torus 2 3).edges.list ()).length == 24) "torus"
  ensure (((hypercube 3).edges.list ()).length == 24) "hypercube"
  ensure (((tree 7).edges.list ()).length == 6) "tree"
  ensure (((FinSystem.sum (ring 2) point).nodes.list ()).length == 3) "coproduct"
  let e : (ring 2).Edge := ((0 : Fin 2), Side.next)
  let h : Hom (ring 2) (ring 1) :=
    ⟨fun _ => (0 : Fin 1), fun _ =>
      Path.cons (S := ring 1) ((0 : Fin 1), .prev)
        (.single (S := ring 1) ((0 : Fin 1), .next))⟩
  ensure ((h.route e).edges.length == 2) "multihop edge"
  let double : Hom (ring 1) (ring 1) := ⟨fun _ => (0 : Fin 1), fun _ => h.route e⟩
  ensure (((h.comp double).route e).edges.length == 4) "path substitution"
  ensure (((h.comp (toPoint _)).route e).edges.isEmpty) "zero-hop composition"
  let collapsed := Placement.roundRobin 2 1 (by decide)
  ensure ((collapsed.route e).edges.isEmpty) "colocated"
  let distant := Placement.roundRobin 2 2 (by decide)
  ensure ((distant.route e).edges.length == 1) "one hop"
  for m in [:20] do
    for n in [1:10] do
      if hn : 0 < n then
        let f := Placement.roundRobin m n hn
        for r in List.finRange n do
          let nodes := f.fiber r
          let expected := (List.finRange m).filter (fun x => x.val % n == r.val)
          ensure (nodes.map (·.val) == expected.map (·.val)) s!"fiber {m}/{n}/{r.val}"
          for i in nodes do
            for d in [Direction.prev, Direction.next] do
              let route := Protocol.Direct.ring m n hn
              let flow := (FinSystem.ringExchange m d.side).port
              let a := route.channel flow i
              let b := route.channel flow (neighbor i d.side)
              ensure (b.source == some a.pid && b.recvRank.isSome == a.sendRank.isSome) "matched route"
  IO.println "FinSystem and placement passed"

open LLVOS.Memory in
private def testMemory : IO Unit := do
  let gib := 1024^3
  let entries : List (Shard (ring 2)) :=
    [⟨(0 : Fin 2), 0, ⟨0, 8*gib⟩⟩, ⟨(1 : Fin 2), 1, ⟨0, 8*gib⟩⟩]
  let arena : Region (ring 2) :=
    ⟨23, 2, entries, fun _ => 8*gib, by decide +revert⟩
  let pieces ← IO.ofExcept (arena.resolve ⟨23, 2, ⟨6*gib, 4*gib⟩⟩)
  ensure (pieces.map (·.bytes) == [⟨6*gib, 2*gib⟩, ⟨0, 2*gib⟩]) "16 GiB logical region"
  rejects (arena.resolve ⟨23, 1, ⟨0, 1⟩⟩) "stale"
  rejects (arena.resolve ⟨23, 2, ⟨16*gib, 1⟩⟩) "exceeds"
  ensure (← IO.ofExcept (arena.resolve ⟨23, 2, ⟨16*gib, 0⟩⟩)).isEmpty "empty end slice"
  ensure (!valid (fun _ => 4*gib) entries) "insufficient capacity"
  ensure (!valid (fun _ => 8*gib) (entries ++ entries)) "aliased physical storage"
  for m in [1:9] do
    for n in [1:6] do
      if hn : 0 < n then
        let f := FinSystem.roundRobin m n hn
        for total in [1:17] do
          let ss := Storage.shards f total
          ensure (capacity ss == total * 8 && valid (fun _ => total * 8) ss) "arena packing"
          for i in [:total+1] do
            for k in [:total-i+1] do
              let span := fragments ss (8*i) (8*k)
              ensure (capacity span == 8*k) "fragment extent"
  ensure ((World.trace .cold [.init, .start, .drain, .complete, .finalize, .close]) == some .closed)
    "drain completes a live operation"
  ensure ((World.trace .cold [.init, .start, .drain, .finalize]).isNone) "unfinished operation"
  ensure ((World.trace .cold [.init, .drain, .finalize, .close, .finalize]).isNone) "one-shot shutdown"
  IO.println "Distributed ranges and lifetimes passed"

-- Compare the CLI's checked graph lowering with the straight-line compiler
-- used by compile_ownership, including print positions and exact site IDs.
private def checkStraightLine (text : String) : IO CheckedProgram := do
  let original ← IO.ofExcept (compile text)
  let .llo p ← IO.ofExcept (← parseInput text) | throw (IO.userError "expected straight-line image")
  ensure (p.encode == original.encode) "straight-line image changed"
  return p

private def parseFile (path : String) : IO CheckedProgram := do
  checkStraightLine (← IO.FS.readFile path)

private def testCompiler : IO Unit := do
  for file in ["concept/squares.llo", "examples/hello.llo", "examples/reduce.llo",
               "examples/ring.llo", "examples/stencil.llo", "examples/memory.llo", "examples/split.llo",
               "examples/shared.llo", "examples/multihost.llo"] do
    let p ← parseFile file
    let q ← IO.ofExcept (CheckedProgram.decode p.encode)
    ensure (q.encode == p.encode) s!"image roundtrip for {file}"
    rejects (specialize p 0) "MPI world size"
    rejects (emit p 4 4) "outside MPI world"
    for n in [1, 2, 3, 4, 8] do
      let family ← IO.ofExcept (specialize p n)
      for rank in List.finRange n do
        let moduleText := (family rank).ir
        ensure (moduleText.startsWith s!"; LLVOS world={n} rank={rank.val}") "rank specialization"
        ensure (moduleText.contains "define void @llvos_entry") "JIT entry"
      let output ← IO.ofExcept (Reference.run q n)
      let values := output.map (·.result)
      if file == "examples/memory.llo" then ensure (values == #[8,14,72]) "memory checksums"
      if file == "examples/split.llo" then ensure (values == #[8,14,94]) "crossing put and two loans"
      if file == "examples/shared.llo" then ensure (values == #[154]) "shared writes"
      if file == "examples/multihost.llo" then
        ensure (values == #[154,132]) "mixed mapping, exchanges and additive commit"
      if file == "examples/reduce.llo" then ensure (values == #[385]) "sum of squares"
      if file == "examples/ring.llo" then
        ensure (values == #[37,1,2,5,10,17,26,98]) "logical ring"
      if file == "examples/hello.llo" then ensure (values.size == n) "flat spawn count"

  let memory ← IO.FS.readFile "examples/memory.llo"
  let mem ← IO.ofExcept (compile memory)
  rejects (emit mem 1 0 #[] (some 32)) "needs 64 arena bytes"
  let _ ← IO.ofExcept (emit mem 2 0 #[] (some 32))
  let large ← IO.ofExcept (compile "system @x = ring 2\ndefine llo @boot() {\n%a = alloc i64 2147483648 across all\nrelease %a\nret void\n}")
  let bigPlan ← IO.ofExcept (specialize large 2)
  ensure ((bigPlan (0 : Fin 2)).peakArenaBytes == 8589934592) "64-bit arena planning"
  let bad ← IO.FS.readFile "tests/invalid/window-before-wait.llo"
  rejects (compile bad) "Use 'wait %a' first"
  let split ← IO.FS.readFile "examples/split.llo"
  rejects (compile (split.replace "wait %a" "")) "conflicts with %a"
  rejects (compile ((split.replace "wait %b" "").replace "wait %a" "wait %b")) "conflicts with %a"
  rejects (compile (memory.replace "wait %a" "")) "conflicts with %a"
  rejects (compile (memory.replace "close %first" "")) "close %first"
  rejects (compile (memory.replace "wait %a" "wait %a\n  wait %a")) "already waited on %a"
  rejects (compile (memory.replace "release %whole" "")) "unreleased"
  rejects (compile (memory.replace "from 2 count 4" "from 5 count 4")) "outside"
  rejects (compile (memory.replace "split %data at 4" "split %data at 8")) "nonempty"
  rejects (compile (memory.replace "add %whole from 2 count 4 on 1"
                   "add %whole from 2 count 4 on 1 via rma")) "owner-side"
  let forced ← IO.ofExcept (compile (memory.replace "read %left on 1" "read %left on 1 via local"))
  let _ ← IO.ofExcept (specialize forced 1)
  rejects (specialize forced 2) "cannot reach"
  let shared ← IO.FS.readFile "examples/shared.llo"
  let sameHost ← IO.ofExcept (compile (shared.replace "read %buffer on 4"
                                              "read %buffer on 4 via shared"))
  let _ ← IO.ofExcept (specialize sameHost 2 #[0,0])
  rejects (specialize sameHost 2 #[0,1]) "cannot reach"
  let ordinary ← IO.ofExcept (compile shared)
  let external ← IO.ofExcept (emit ordinary 2 0 #[0,1])
  let internal ← IO.ofExcept (emit ordinary 2 0 #[0,0])
  ensure (external != internal) "cross-host fallback"
  IO.println "Language, reference execution and specialization passed"

-- Enumerate the small example independently of the interval proofs. Inspect
-- each source cut, including several cuts with the very same numeric prefix.
private def checkOwnershipCuts (text : String) (results : Array UInt64) : IO Unit := do
  let src ← IO.ofExcept (Parser.parse text)
  let checked ← checkStraightLine text
  let p := checked.program
  for n in [:src.boot.length + 1] do
    let s ← IO.ofExcept (Verify.run src Verify.initial (src.boot.take n))
    let env ← IO.ofExcept (Check.run p {} 0 s.code.toList)
    let ctx := s.context
    ensure (p.ops.extract 0 s.code.size == s.code && env.slots.size == ctx.next) s!"image prefix {n}"
    let owners := ctx.env.entries.filterMap fun (key, binding) => match binding with
      | .view v => some (key, v)
      | _ => none
    for (name, v) in owners do
      ensure (Ownership.Numeric.regions env v.region == some (v.total, v.shared) &&
        0 < v.count && v.stop ≤ v.total) s!"owner bounds {name} at {n}"
    for i in [:env.slots.size] do
      if let some (.region count shared) := env.slots[i]? then
        let epoch := env.slots.findSome? fun slot => match slot with
          | .window w => if w.view.region == i then w.right.group? else none
          | _ => none
        ensure (Check.activeEpoch env i == epoch) s!"active epoch {i} at {n}"
        for j in [:count] do
          let covering := owners.filter fun (_, v) => v.region == i && v.first ≤ j && j < v.stop
          ensure (covering.length == 1) s!"word {i}/{j} at {n}"
          let v := Slice.mk i count j 1 shared none
          for mode in ([.read, .write, .accumulate 8, .accumulate 99] : List Right) do
            let source := (ctx.available ⟨v, mode⟩).toOption.isSome
            let numeric := (Check.reserve env v mode).toOption.isSome
            ensure (source == numeric) s!"admission {i}/{j} at {n}"
    let mut loanIds := #[]
    for (key, b) in ctx.env.entries do
      let some id := (Ownership.Tickets.ofBinding b).map Prod.fst | continue
      let agrees := match b, env.slots[id]? with
        | .pending _ (.task x) _, some (.task y) | .inputRead _ x _, some (.inputRead y) => x == y
        | .window _ x, some (.window y) | .returned _ x, some (.returned y) => x == y
        | _, _ => false
      ensure (agrees && env.active.contains id && !loanIds.contains id) s!"loan {key} at {n}"
      loanIds := loanIds.push id
    ensure (loanIds.size == (env.slots.filter (·.loan.isSome)).size &&
      loanIds.size == env.active.length) s!"outstanding tickets at {n}"
  for n in [1, 2, 3, 7] do
    let output ← IO.ofExcept (Reference.run checked n)
    ensure (output.map (·.result) == results) s!"bulk writes at size {n}"

private def testOwnership : IO Unit := do
  let text ← IO.FS.readFile "examples/ownership.llo"
  checkOwnershipCuts text #[20, 82]
  checkOwnershipCuts (← IO.FS.readFile "examples/jacobi.llo") #[14757395258967642390]
  for (before, after, reason) in [
      ("wait %a", "", "wait %a"),
      ("wait %b", "", "wait %b"),
      ("wait %a", "wait %b", "wait %a"),
      ("close %write", "", "close %write"),
      ("close %r2", "%q = borrow.window write %head on 0", "close %r2"),
      ("split %right at 2", "split %left at 2", "wait %a"),
      ("merge %left, %mid", "merge %mid, %left", "adjacent"),
      ("merge %left, %mid", "merge %left, %tail", "adjacent"),
      ("release %other", "%bad = borrow.window read %whole from 1 count 1 on 0",
        "uncommitted accumulation epoch"),
      ("close %late", "%x, %y = split %whole at 3", "uncommitted accumulation epoch"),
      ("close %early", "close %early\n  close %early", "open window"),
      ("release %whole", "release %whole\n  %q = borrow.window read %whole on 0", "%whole was released")] do
    rejects (compile (text.replace before after)) reason
  let boot := fun body : String => "define llo @boot() {\n" ++ body ++ "\nret void\n}"
  let alloc := "%a = alloc i64 8 across all\n"
  let split := alloc ++ "%b, %c = split %a at 3\n%d, %e = split %c at 2\n"
  let merged := split ++ "%f = merge %b, %d\n%g = merge %f, %e\nrelease %g"
  let plain ← IO.ofExcept (compile (boot (alloc ++ "release %a")))
  let erased ← IO.ofExcept (compile (boot merged))
  ensure (plain.encode == erased.encode && erased.program.ops.size == 2) "erased partitions"
  for name in ["%a", "%b", "%c", "%d", "%e", "%f", "%g"] do
    let reason := if name == "%g" then "released" else "consumed"
    rejects (compile (boot (merged ++ s!"\n%q = borrow.window read {name} on 0"))) s!"{name} was {reason}"
    rejects (compile (boot (merged ++ s!"\n{name} = alloc i64 1 across all"))) "duplicate"
  rejects (compile (boot (alloc ++ "%b, %b = split %a at 1"))) "duplicate"
  rejects (compile (boot (alloc ++ "%b, %c = split %a at 0"))) "nonempty"
  rejects (compile (boot (split ++ "%u, %v = split %a at 2"))) "%a was consumed by split"
  rejects (compile (boot (split ++ "%x = alloc i64 8 across all\n" ++
    "%l, %r = split %x at 3\n%bad = merge %b, %r"))) "same allocation"
  -- A legal upper-bound cut must not require enumerating the allocation.
  let _ ← IO.ofExcept (compile (boot ("%a = alloc.shared i64 1152921504606846975 across all\n" ++
    "%b, %c = split %a at 1152921504606846974\n%w = borrow.window read %c on 0\n" ++
    "close %w\n%d = merge %b, %c\nrelease %d")))
  IO.println "Source ownership, loan tickets and erased partitions passed"

private def testDiagnostics : IO Unit := do
  let boot := fun body : String => "define llo @boot() {\n" ++ body ++ "\nret void\n}"
  let launch := "%a = spawn @square(i64 %pid) on all\n"
  let field := launch ++ "%v = wait %a\n"
  let alloc := "%x = alloc i64 4 across all\n"
  let window := fun right => alloc ++ s!"%w = borrow.window {right} %x on 0\n"
  for (body, reason) in [
      ("wait %a", "no pending operation %a"),
      (launch ++ "wait %aa", "Check the ticket name. Only %a is pending"),
      (launch, "line 2: unjoined operation %a at ret void. Use 'wait %a' first"),
      (window "read", "line 3: unclosed window %w at ret void. Use 'close %w' first"),
      (alloc, "line 2: unreleased allocation or slice %x at ret void. Use 'release %x' first"),
      (launch ++ launch, "duplicate"),
      (launch ++ "wait %a\nwait %a", "line 4: already waited on %a at line 3"),
      ("%size = spawn @identity(i64 0) on all", "reserved"),
      ("%a = spawn @bad(i64 9) on 0", "unknown worker"),
      ("%a = spawn @identity(i64 18446744073709551616) on all", "exceeds"),
      (field ++ "release %v\nprint i64 %v", "released"),
      (field ++ "%x = iexchange i64 %v to next", "needs a ring"),
      (alloc ++ "%j = launch @fill(i64 %v) write %x", "launch takes a literal or %index"),
      (window "write" ++ "window.put i64 %v to %w", "window.put takes a literal"),
      (window "read" ++ "release %x", "Use 'close %w' first"),
      (window "read" ++ "window.put i64 3 to %w", "has 'read' access. Use 'borrow.window write'"),
      (window "add" ++ "%s = window.sum i64 %w", "has 'add' access. Use 'borrow.window read'"),
      (window "write" ++ "window.add i64 1 to %w", "has 'write' access. Use 'borrow.window add'"),
      (window "add" ++ "%g = spawn @identity(i64 1) on 1\n%v = wait %g\nwindow.add i64 %v to %w",
        "field %v does not cover window borrower"),
      (alloc ++ "%l, %r = split %x at 1\nrelease %l", "merge"),
      (alloc ++ "%l, %r = split %x at 1\nrelease %x", "%x was consumed by split on line 3"),
      ("%g = spawn @identity(i64 1)", "spawn @worker(i64 ARG) on PID_OR_ALL"),
      ("%g = spawn @identity(i64 1, i64 2) on all", "spawn @worker(i64 ARG) on PID_OR_ALL"),
      ("%x = alloc i64 4", "alloc TYPE COUNT across all"),
      ("print %v", "print i64 %field"),
      ("%g = spwan @identity(i64 1) on all", "unknown process instruction 'spwan'"),
      ("call void @MPI_Finalize()", "unknown process instruction 'call'")] do
    rejects (compile (boot body)) reason
  let both := "system @x = ring 2\n" ++ boot (field ++
      "%r = iexchange i64 %v to next\n%s = iexchange i64 %v to prev\nwait %s\nrelease %v\nwait %r")
  rejects (compile both) "still borrowed"
  let overflow ← IO.ofExcept (compile (boot "%a = spawn @square(i64 18446744073709551615) on 0\nwait %a"))
  ensure ((← IO.ofExcept (Reference.run overflow 1)).map (·.result) == #[1]) "wrapping i64"
  let badRank ← IO.ofExcept (compile (boot "%a = spawn @identity(i64 %rank) on 2\nwait %a"))
  rejects (specialize badRank 2) "outside system"
  IO.println "Negative cases and arithmetic passed"

private def testCoTangent : IO Unit := do
  let readMode : Right := .read
  let writeMode : Right := .write
  let first : Right := .accumulate 0
  let other : Right := .accumulate 1
  ensure (readMode.compatible readMode && first.compatible first) "shared modes"
  ensure (!(first.compatible other || first.compatible readMode || first.compatible writeMode ||
    writeMode.compatible writeMode)) "no mixed-mode loans or incompatible epochs"
  ensure (CoTangent.pullbackCopy ([1,2,2,3] : List UInt64) == 8) "multiplicity"
  ensure (CoTangent.pullbackCopy ([] : List UInt64) == 0) "no writers"

  let source ← IO.FS.readFile "examples/cotangent.llo"
  let p ← IO.ofExcept (compile source)
  let q ← IO.ofExcept (CheckedProgram.decode p.encode)
  for n in [1,2,3,5,6] do
    let values ← IO.ofExcept (Reference.run q n)
    ensure (values.map (·.result) == #[24,48]) "cotangent sums"
    let _ ← IO.ofExcept (specialize q n)
  let early ← IO.FS.readFile "tests/invalid/partial-cotangent.llo"
  rejects (compile early) "uncommitted accumulation epoch. Use 'close %second' first"
  rejects (compile (source.replace "window.add i64 %deltas to %many"
                   "%read = borrow.window read %dx on 0")) "conflicts"
  rejects (compile (source.replace "close %many" "close %many\n  window.add i64 1 to %many")) "open window"
  rejects (compile (source.replace "on all\n  %deltas" "on 0\n  %deltas")) "does not cover"
  rejects (compile (source.replace "read %dx on 0" "read %dx on all")) "only additive"
  rejects (compile (source.replace "add %dx from 2" "write %dx from 2")) "conflicts"
  let cancel := source.replace "window.add i64 %deltas to %many" <|
    "window.add i64 18446744073709551615 to %many\n  window.add i64 1 to %many"
  let overflow ← IO.ofExcept (compile cancel)
  let result ← IO.ofExcept (Reference.run overflow 3)
  ensure (result.map (·.result) == #[4,8]) "wrapped partial sums"
  IO.println "Cotangent accumulation and epoch isolation passed"

-- Structural decoding must never suffice to obtain an executable program.
private def unchecked : Program := ⟨.flat, #[], #[.print 7], none⟩

#guard_msgs (drop info) in
#check_failure specialize unchecked 1
#guard_msgs (drop info) in
#check_failure emit unchecked 1 0
#guard_msgs (drop info) in
#check_failure Reference.run unchecked 1

private def wireImage (raw : Program) (version := CheckedProgram.imageVersion) : String :=
  (Lean.Json.mkObj [("version", Lean.toJson version), ("program", Lean.toJson raw)]).compress

private def testCheckedProgram : IO Unit := do
  let checkBad := fun (raw : Program) (reason : String) => do
    rejects raw.check reason
    rejects (CheckedProgram.decode (wireImage raw)) reason
    let response := specializeImage (wireImage raw) "[]" 2 0 1024
    ensure (response.startsWith "error: " && response.contains reason) "FFI admission"
  let mk := fun (ops : Array Op) => Program.mk (.ring (.fixed 2)) #[.identity] ops none
  let start := Op.spawn 0 0 .pid .all
  let finish := Op.wait 0 .all (some 0)
  checkBad unchecked "live field"
  checkBad ⟨.flat, #[⟨#[], .reg 1, .i64, .i64, none, #[]⟩], #[], none⟩ "worker register"
  for count in [Operand.reg 0, .lit 64, .lit 18446744073709551615] do
    let worker : Worker := ⟨#[.binary .lshr (.reg 0) count], .reg 1, .i64, .i64, none, #[]⟩
    checkBad ⟨.flat, #[worker], #[], none⟩ "0..63"
  let graphWorker := fun (graph : SSA.Graph) => {Worker.identity with graph? := some graph}
  let invalidGraph := fun (graph : SSA.Graph) (reason : String) =>
    checkBad ⟨.flat, #[graphWorker graph], #[], none⟩ reason
  invalidGraph #[⟨#[], #[], .jump 1⟩] "missing block"
  invalidGraph #[⟨#[], #[], .ret none⟩] "return type"
  invalidGraph #[⟨#[], #[(1, .external 64)], .ret (some (.reg 1))⟩] "external operation"
  invalidGraph #[⟨#[], #[(1, .cast .trunc 64 8 (.reg 0))], .ret (some (.reg 1))⟩] "type or dominance"
  invalidGraph #[⟨#[], #[], .jump 1⟩, ⟨#[⟨1, .int 64, #[]⟩], #[], .ret (some (.reg 1))⟩] "phi inputs"
  invalidGraph #[⟨#[], #[(1, .sqrt .f64 (.reg 0))], .ret (some (.reg 1))⟩] "type or dominance"
  invalidGraph #[⟨#[], #[(1, .fpCast .i64 .f64 (.reg 0)), (2, .binary .add 64 (.reg 1) (.lit 1))],
    .ret (some (.reg 2))⟩] "type or dominance"
  invalidGraph #[⟨#[], #[(1, .fpSelect .f32 (.lit 1) (.lit 0) (.lit 0x100000000))],
    .ret (some (.reg 0))⟩] "type or dominance"
  let typed := graphWorker #[⟨#[], #[(1, .sqrt .f64 (.reg 0))], .ret (some (.reg 1))⟩]
  let sqrtProgram : Program := ⟨.flat, #[{typed with input := .f64, output := .f64}], #[], none⟩
  discard <| IO.ofExcept (CheckedProgram.decode (wireImage sqrtProgram))
  rejects (CheckedProgram.decode (wireImage sqrtProgram 8)) "requires LLVOS image version 9"
  let returning := graphWorker #[⟨#[], #[], .ret (some (.reg 0))⟩]
  checkBad ⟨.flat, #[{ returning with body := Worker.square.body }], #[], none⟩ "ambiguous worker"
  -- Raw numeric images and the FFI must enforce the same types as source
  -- admission, even for unused workers and fields exchanged through tickets.
  let single : Worker := ⟨#[], .reg 0, .f32, .f32, none, #[]⟩
  let fp := fun (ops : Array Op) => Program.mk (.ring (.fixed 2)) #[single, .identity] ops none
  let badWorker := fun (step : Calculation) (reason : String) =>
    checkBad ⟨.flat, #[⟨#[step], .reg 1, .f32, .f32, none, #[]⟩], #[], none⟩ reason
  badWorker (.binary .add (.reg 0) (.lit 0)) "type mismatch"
  badWorker (.fp .mul .i64 (.lit 0) (.lit 1)) "type mismatch"
  badWorker (.fp .add .f64 (.reg 0) (.lit 0)) "type mismatch"
  badWorker (.fp .sub .f32 (.reg 0) (.lit 0x100000000)) "nonzero upper bits"
  badWorker (.sqrt .i64 (.reg 0)) "type mismatch"
  badWorker (.cast .f32 .i64 (.reg 0)) "invalid cast"
  badWorker (.cast .f32 .f32 (.reg 0)) "invalid cast"
  badWorker (.cast .i64 .f32 (.reg 0)) "type mismatch"
  checkBad ⟨.flat, #[{ single with output := .f64 }], #[], none⟩ "type mismatch"
  checkBad ⟨.flat, #[{ single with result := .lit 0x100000000 }], #[], none⟩ "nonzero upper bits"
  checkBad (fp #[start]) "type mismatch"
  checkBad (fp #[.spawn 0 0 (.lit 0x100000000) .all]) "nonzero upper bits"
  let xs := #[Op.spawn 0 0 (.lit 1) .all, finish]
  for op in [Op.reduce 1 0, .fpReduce 1 0 .f64, .fieldAdd 1 0 0, .fpField 1 0 0 .f64 .mul,
             .spawn 1 1 (.field 0) .all] do
    checkBad (fp (xs.push op)) "type mismatch"
  checkBad (fp (xs ++ #[.exchange 1 0 .next, .wait 1 .all (some 1), .reduce 2 1])) "type mismatch"
  checkBad (mk #[start, finish, .fpField 1 0 0 .i64 .add]) "type mismatch"
  checkBad (mk #[start, finish, .fpReduce 1 0 .i64]) "type mismatch"
  checkBad ⟨.ring (.fixed 0), #[], #[], none⟩ "ring size"
  checkBad ⟨.grid 0 1 false false, #[], #[], none⟩ "grid size"
  checkBad ⟨.grid 65536 65536 true true, #[], #[], none⟩ "grid size"
  checkBad (mk #[start, finish, .exchange 1 0 .north]) "direction outside"
  checkBad ⟨.grid 2 3 false false, #[.identity], #[start, finish, .exchange 1 0 .prev], none⟩
    "direction outside"
  checkBad (mk #[.spawn 0 1 .pid .all]) "unknown worker"
  checkBad (mk #[.spawn 0 0 .pid (.one 2)]) "logical process"
  checkBad (mk #[start, finish, start]) "fresh site"
  checkBad (mk #[start, .wait 0 (.one 1) none]) "membership"
  checkBad (mk #[start, .wait 0 .all (some 3)]) "own ticket"
  checkBad (mk #[start, finish, finish]) "pending group"
  checkBad (mk #[start, finish, .exchange 1 0 .next]) "live resource"
  checkBad (mk #[start, finish, .exchange 1 0 .next, .release 0]) "field transition"
  checkBad (mk #[start, finish, .release 0, .print 0]) "unavailable field"
  checkBad (mk #[start, finish, .reduce 1 0, .reduce 2 1]) "full field"
  checkBad (mk #[start, .fieldAdd 1 0 0]) "live field"
  checkBad (mk #[start, finish, .release 0, .fieldAdd 1 0 0]) "unavailable field"
  checkBad (mk #[start, finish, .reduce 1 0, .fieldAdd 2 0 1]) "two full fields"
  checkBad (mk #[start, finish, .fieldAdd 0 0 0]) "fresh site"
  let data := Slice.mk 0 8 0 8 false none
  let alloc := Op.memory (.alloc data)
  let read := Window.mk data (.one 0) .read .auto
  let add := Window.mk data .all (.accumulate 1) .auto
  let many := #[alloc, .memory (.borrow 1 add), .memory (.borrow 2 add)]
  let dst := { data with region := 1 }
  let inputs := #[alloc, .memory (.alloc dst), .memory (.startRead 2 data)]
  let launched := inputs.push (.memory (.stencil 3 dst 0 ⟨0, #[]⟩))
  let done := launched.push (.memory (.awaitTask 3))
  checkBad (fp #[alloc, .memory (.launch 1 data 0 none)]) "type mismatch"
  checkBad (fp launched) "type mismatch"
  let floats := { data with element? := some ScalarType.f32 }
  let typed := Op.memory (.alloc floats)
  checkBad (fp #[typed, .memory (.launch 1 data 1 none)]) "type mismatch"
  checkBad (fp #[typed, .memory (.launch 1 floats 0 (some 0x100000000))]) "nonzero upper bits"
  checkBad (fp #[typed, .memory (.shardSum floats 1)]) "type mismatch"
  checkBad (fp #[typed, .memory (.borrow 1 { read with view := floats, right := .write })]) "read or add"
  let fpDeltas := #[typed, Op.memory (.borrow 1 { add with view := { floats with count := 1 } })]
  checkBad (fp (fpDeltas.push (.memory (.add 1 .all (.lit 0x100000000))))) "nonzero upper bits"
  let _ ← IO.ofExcept (fp (fpDeltas ++ #[.memory (.add 1 .all (.lit 0x3f800000)),
    .memory (.close 1 true), .memory (.free 0)])).check
  -- The encoded kernel cannot swap a read for a write, skip an output,
  -- invent an address or consume a pending argument as a scalar window.
  let copy : SliceKernel := ⟨#[⟨.read, .f32⟩, ⟨.write, .f32⟩], none,
    #[⟨#[], #[(3, .fpExternal .f32)], .ret none⟩], #[(3, .load 0 (.reg 0))], #[#[.reg 3]]⟩
  let loans := #[typed, Op.memory (.alloc { floats with region := 1 }),
    .memory (.lend 2 ⟨floats, .all, .read, .kernel⟩),
    .memory (.lend 3 ⟨{ floats with region := 1 }, .all, .write, .kernel⟩)]
  let call := fun k => loans.push (.memory (.dispatch 2 k none))
  let complete := fun k => fp (call k ++ #[.memory (.reclaim 2 true),
    .memory (.reclaim 3 true), .memory (.free 1), .memory (.free 0)])
  discard <| IO.ofExcept (CheckedProgram.decode (wireImage (complete copy)))
  rejects (CheckedProgram.decode (wireImage (complete copy) 8)) "requires LLVOS image version 9"
  checkBad (fp loans) "loans without dispatch"
  checkBad (fp ((call copy).push (.memory (.close 2 true)))) "wrong kind"
  checkBad (fp ((call copy).push (.memory (.dispatch 2 copy none)))) "missing kernel arguments"
  checkBad (complete {copy with results := #[#[]]}) "every output"
  checkBad (complete {copy with effects := #[]}) "missing slice kernel effect"
  checkBad (complete {copy with effects := #[(3, .load 1 (.reg 0))]}) "read argument"
  checkBad (complete {copy with effects := #[(3, .load 0 (.reg 3))]}) "type or dominance"
  checkBad (complete {copy with params := #[⟨.read, .f32⟩, ⟨.add, .f32⟩]}) "kernel signature"
  checkBad (mk #[start, finish, .broadcast 1 0]) "follow its reduction"
  checkBad (mk #[start, finish, .reduce 1 0, .broadcast 2 0]) "follow its reduction"
  let buffer := { data with region := 1 }
  let write := xs.push (.memory (.alloc buffer))
  checkBad (fp (write.push (.memory (.shardFill buffer 0)))) "type mismatch"
  checkBad (fp (write ++ #[.memory (.borrow 2 { add with view := buffer, right := .accumulate 2 }),
    .memory (.add 2 .all (.field 0))])) "type mismatch"
  let paired := fun (ops : Array Op) =>
    { (mk ops) with workers := #[{ Worker.identity with extra := #[.i64], result := .reg 1 }] }
  checkBad (paired #[start]) "multi-argument worker"
  checkBad (paired launched) "missing stencil center input"
  let pairOps := inputs ++ #[Op.memory (.startRead 3 data), .memory (.stencil 4 dst 0 ⟨0, #[]⟩)]
  checkBad (mk pairOps) "invalid stencil center input"
  checkBad (paired (pairOps.push (.memory (.free 0)))) "conflicting loan"
  let _ ← IO.ofExcept (paired (pairOps ++ #[.memory (.awaitTask 4), .memory (.finishRead 3 0),
    .memory (.finishRead 2 0), .memory (.free 0), .memory (.free 1)])).check
  let inPlace := inputs.push (.memory (.stencil 3 dst 0 ⟨0, #[.neighbors, .output]⟩))
  let resumed := inPlace ++ #[Op.memory (.awaitTask 3), .memory (.finishRead 2 0),
    .memory (.free 0), .memory (.free 1)]
  let _ ← IO.ofExcept (paired resumed).check
  rejects (CheckedProgram.decode (wireImage (paired resumed) 8)) "requires LLVOS image version 9"
  checkBad (paired (inPlace.push (.memory (.borrow 4 {read with view := dst})))) "conflicting loan"
  checkBad (paired (inputs.push (.memory (.stencil 3 data 0 ⟨0, #[.left, .output]⟩)))) "conflicting loan"
  checkBad (paired (inputs.push (.memory (.stencil 3 dst 0 ⟨0, #[.left, .element]⟩)))) "read count"
  checkBad (paired (inputs.push (.memory (.stencil 3 dst 0 ⟨0, #[.output, .index]⟩)))) "read count"
  checkBad (paired (inputs.push (.memory (.stencil 3 dst 0 ⟨0, #[.left, .right, .output]⟩)))) "arguments"
  checkBad (mk inputs) "missing stencil launch"
  checkBad (mk (inputs.push (.memory (.stencil 4 dst 0 ⟨0, #[]⟩)))) "wrong stencil ticket"
  checkBad (mk (inputs.push (.memory (.stencil 3 dst 1 ⟨0, #[]⟩)))) "invalid stencil"
  checkBad (mk (inputs.push (.memory (.stencil 3 data 0 ⟨0, #[]⟩)))) "conflicting loan"
  checkBad (mk (launched.push (.memory (.launch 4 data 0 none)))) "conflicting loan"
  checkBad (mk (launched.push (.memory (.borrow 4 { read with view := dst })))) "conflicting loan"
  checkBad (mk (launched.push (.memory (.finishRead 2 0)))) "must follow its task wait"
  checkBad (mk (done.push (.memory (.finishRead 2 1)))) "wrong stencil input"
  checkBad (mk (done ++ #[.memory (.free 1), .memory (.finishRead 2 0)])) "must follow its task wait"
  let _ ← IO.ofExcept (mk (done ++ #[.memory (.finishRead 2 0), .memory (.free 0), .memory (.free 1)])).check
  checkBad (mk #[alloc, .memory (.borrow 1 { read with view.first := 8 })]) "invalid slice"
  checkBad (mk #[alloc, .memory (.borrow 1 { read with view.shared := true })]) "invalid slice"
  checkBad (mk #[alloc, .memory (.borrow 1 { read with route := .shared })]) "alloc.shared"
  checkBad (mk #[alloc, .memory (.free 0), .memory (.borrow 1 read)]) "invalid allocation"
  checkBad (mk #[alloc, .memory (.launch 1 data 0 none), .memory (.borrow 2 read)]) "conflicting loan"
  checkBad (mk #[alloc, .memory (.borrow 1 read), .memory (.put 1 0)]) "write access"
  checkBad (mk #[alloc, .memory (.borrow 1 { add with right := .accumulate 9 })]) "group"
  checkBad (mk (many.push (.memory (.close 1 true)))) "commit boundary"
  checkBad (mk (many.push (.memory (.add 1 (.one 0) .pid)))) "participants"
  checkBad (mk (many ++ #[.memory (.close 1 false), .memory (.borrow 3 read)])) "conflicting loan"
  let shard := Op.memory (.shardSum data 1)
  let fill := Op.memory (.shardFill data 1)
  checkBad (mk #[alloc, .memory (.shardSum { data with count := 9 } 1)]) "invalid slice"
  checkBad (mk #[alloc, .memory (.shardSum data 0)]) "fresh site"
  checkBad (mk #[alloc, .memory (.free 0), shard]) "invalid allocation"
  checkBad (mk #[alloc, shard, .release 1, fill]) "unavailable field"
  checkBad (mk #[alloc, shard, .reduce 2 1, .memory (.shardFill data 2)]) "full field"
  checkBad (mk #[alloc, shard, .memory (.borrow 2 read), fill]) "conflicting loan"
  checkBad (mk #[alloc, .memory (.launch 1 data 0 none), .memory (.shardSum data 2)])
    "conflicting loan"
  let good := mk (many ++ #[.memory (.close 1 false), .memory (.close 2 true), .memory (.free 0)])
  let checked ← IO.ofExcept good.check
  ensure ((← IO.ofExcept (CheckedProgram.decode checked.encode)).program == good) "verified image"
  rejects (CheckedProgram.decode checked.windowImageV2) "unsupported LLVOS image version 2"
  rejects (CheckedProgram.decode checked.imageV3) "unsupported LLVOS image version 3"
  rejects (CheckedProgram.decode checked.imageV4) "unsupported LLVOS image version 4"
  rejects (CheckedProgram.decode checked.imageV5) "unsupported LLVOS image version 5"
  rejects (CheckedProgram.decode checked.imageV6) "unsupported LLVOS image version 6"
  rejects (CheckedProgram.decode checked.imageV7) "unsupported LLVOS image version 7"
  rejects (CheckedProgram.decode (wireImage good 99)) "unsupported LLVOS image version"
  rejects (CheckedProgram.decode good.encode) "version"
  let shared ← parseFile "examples/shared.llo"
  ensure ((specializeImage shared.encode "[]" 2 0 1024).contains "inconsistent shared-memory flag")
    "missing domain discovery"
  IO.println "Checked numeric IR, lifecycle and versioned images passed"

private def testLaunch : IO Unit := do
  let source ← IO.FS.readFile "examples/shared.llo"
  let shared ← IO.ofExcept (compile (source.replace "read %buffer on 4" "read %buffer on 4 via shared"))
  for domains in [#[1,1], #[9,9], #[0,0,1], #[0]] do
    ensure ((emit shared 2 0 domains).toOption.isNone) "invalid map before route selection"
    let map := (Lean.toJson domains).compress
    ensure ((specializeImage shared.encode map 2 0 1024).startsWith "error: invalid")
      "domain rejection at the launcher boundary"
  for domains in [#[], #[0,0]] do
    let _ ← IO.ofExcept (emit shared 2 0 domains)
  ensure (!(specializeImage shared.encode "[0,0]" 2 0 1024).startsWith "error:") "valid leader"
  rejects (emit shared 2 0 #[0,1]) "cannot reach"
  ensure ((specializeImage shared.encode "[0,1]" 2 0 1024).contains "cannot reach") "split hosts"
  let p ← IO.ofExcept (compile source)
  let limited ← IO.ofExcept (p.configure none (some "80") none)
  let _ ← IO.ofExcept (emit limited 2 0 #[0,1])
  rejects (emit limited 2 1 #[0,0]) "needs 136"
  rejects (emit limited 2 1) "needs 136"
  let moved ← IO.ofExcept (p.configure (some "2,2,0,2,2") (some "112") (some "shared"))
  let movedPlan ← IO.ofExcept (Protocol.bind moved 3)
  ensure (((List.finRange 3).map fun r => (movedPlan.project r).pids) == [[2],[],[0,1,3,4]])
    "indexed inverse preserves PID order"
  let defaultPlan ← IO.ofExcept (Protocol.bind limited 3)
  ensure (((List.finRange 3).map fun r => (defaultPlan.project r).pids) == [[0,3],[1,4],[2]])
    "host limit preserves cyclic placement"
  let _ ← IO.ofExcept (emit moved 3 2 #[0,1,1])
  rejects (emit moved 3 2 #[0,1,0]) "needs 136"
  let decoded ← IO.ofExcept (CheckedProgram.decode moved.encode)
  ensure (decoded.encode == moved.encode) "configured image round trip"
  for bad in ["", ",", "1,", "-1", "2, 0", "0_0,1", "2147483647"] do
    rejects (p.configure (some bad) none none) "LLVOS_PLACEMENT"
  for bad in ["1", "1,2,4,0,1", "2,0,0,0,0,0"] do
    let q ← IO.ofExcept (p.configure (some bad) none none)
    rejects (Reference.run q 3) "LLVOS_PLACEMENT"
    rejects (Protocol.bind q 3) "LLVOS_PLACEMENT"
  for bad in ["", "-1", "1_0", "18446744073709551616"] do
    rejects (p.configure none (some bad) none) "LLVOS_HOST_LIMIT_BYTES"
  rejects (p.configure none none (some "unknown")) "LLVOS_WINDOW_DISABLE"
  for line in ["data 1_0 0", "data 1 0_0", "data 1 0 1_0"] do
    rejects (RankTrace.Event.parse line) "invalid"
  let _ ← IO.ofExcept (RankTrace.Event.parse "data 01 00 010")
  let flat ← parseFile "examples/hello.llo"
  let flat ← IO.ofExcept (flat.configure (some "1,1") none none)
  ensure ((← IO.ofExcept (Reference.run flat 2)).all (·.rank == 1)) "flat colocation"
  IO.println "Launch agreement, PID coverage, domain leaders and aggregate admission passed"

open LLVOS.Protocol in
private def testGrid : IO Unit := do
  let text ← IO.FS.readFile "examples/grid.llo"
  for (replacement, error) in [("grid 0 3", "grid size"), ("grid 3 0", "grid size"),
      ("grid 65536 65536", "grid size"), ("grid 2 3 periodic x", "periodic rows"),
      ("ring 6", "direction outside")] do
    rejects (compile (text.replace "grid 2 3" replacement)) error
  rejects (compile (text.replace "on 0" "on 6")) "outside grid"
  rejects (compile (text.replace "to neighbors" "to neighbors via device")) "LLVOS supports CPU exchange only"
  rejects (compile (text.replace "  %north = wait %n" "")) "borrowed"
  for (suffix, totals) in [("", #[15,6,16,12]), (" periodic rows", #[21,21,16,12]),
      (" periodic cols", #[15,6,21,21]), (" periodic both", #[21,21,21,21])] do
    let p ← IO.ofExcept (compile (text.replace "grid 2 3" ("grid 2 3" ++ suffix)))
    let plan ← IO.ofExcept (bind p 2)
    let a := plan.project 0
    let ports := a.steps.filterMap fun step => match step with
      | .exchange _ _ dir _ => some dir
      | _ => none
    ensure (ports == [.north,.south,.west,.east]) "Cartesian order"
    let check := fun steps => plan.accepts (fun r =>
      if r.val == 0 then { a with steps } else plan.project r)
    let some n := a.steps[2]? | throw (IO.userError "missing north")
    let some s := a.steps[3]? | throw (IO.userError "missing south")
    ensure (check a.steps && !check (a.steps.eraseIdx 2) &&
      !check ((a.steps.set 2 s).set 3 n)) "drop or reorder grid tickets"
    let result ← IO.ofExcept (Reference.run p 2)
    let values := (List.range' 1 4).map fun ticket =>
      ((result.filter (·.site == ticket)).map (·.result.toNat)).toList.sum
    ensure (values.toArray == totals) "nonperiodic and periodic reductions"
  IO.println "Grid slots, axis bounds, reverse waits and boundary values passed"

open LLVOS.Protocol in
private def testProtocol : IO Unit := do
  -- Same collective signatures, distinct inputs. The global order must
  -- survive projection, even on ranks with no logical work.
  let p ← IO.ofExcept (compile "system @s = ring 5
define llo @boot() {
  %a = spawn @identity(i64 %pid) on all
  %b = spawn @square(i64 %pid) on all
  %x = wait %a
  %y = wait %b
  %left = reduce.add i64 %x
  %right = reduce.add i64 %y
  print i64 %left
  print i64 %right
  ret void
}")
  let plan ← IO.ofExcept (Protocol.bind p 2)
  let q := plan.project 1
  ensure (plan.accepts plan.project && q.pids == [1,3]) "round-robin plan"
  let mutate := fun (candidate : Projection) =>
    plan.accepts (fun r => if r.val == 1 then candidate else plan.project r)
  ensure (!mutate { q with pids := [1,1] }) "duplicate logical member with same count"
  ensure (!mutate { q with pids := [1,4] }) "wrong logical member with same count"
  let first : LocalStep := .world (.sum 2 0 0)
  let second : LocalStep := .world (.sum 3 1 0)
  let change := fun (a b : LocalStep) => { q with steps := q.steps.set 4 a |>.set 5 b }
  ensure (mutate (change first second)) "expected reductions"
  ensure (!mutate (change second first)) "permuted collective order"
  ensure (!mutate (change (.world (.sum 2 1 0)) second)) "swapped reduction input"
  ensure (!mutate (change (.world (.sum 2 0 1)) second)) "wrong collective root"
  ensure (!mutate (change first first)) "duplicate collective"
  let sparse ← IO.ofExcept (Protocol.bind p 6)
  ensure ((sparse.project 5).pids.isEmpty &&
    (sparse.project 0).obligations == (sparse.project 5).obligations) "idle rank obligations"
  ensure (!sparse.accepts (fun r => if r.val == 5 then { sparse.project r with steps := [] } else sparse.project r))
    "idle participant dropped"
  let stencil ← parseFile "examples/stencil.llo"
  let ringPlan ← IO.ofExcept (Protocol.bind stencil 2)
  let left := ringPlan.project 0
  let some (Step.exchange id src dir rows) := left.steps[2]? | throw (IO.userError "missing exchange")
  ensure (rows.map (·.pid) == [0,2,4,6] && rows.map (·.source) == [6,1,3,5].map some &&
    rows.map (·.destination) == [1,3,5,0].map some) "ring PID projection"
  let replace := fun (links : List Channel) =>
    let steps := left.steps.set 2 (.exchange id src dir links)
    ringPlan.accepts (fun r => if r.val == 0 then { left with steps } else ringPlan.project r)
  ensure (replace rows && !replace rows.reverse && !replace (rows.drop 1)) "exchange sequence"
  let row :: rest := rows | throw (IO.userError "missing local row")
  ensure (!replace ({ row with sendRank := none } :: rest)) "lost remote send"
  ensure (!replace ({ row with source := some 1 } :: rest)) "wrong logical receive"
  let dual := fun n => ringExchange n Side.next
  let reverse := fun n => ringExchange n Side.prev
  for m in [1,2] do
    if hm : 0 < m then
      let x : Fin m := ⟨0, hm⟩
      let prev : Fin m × Side := (reverse m).edge x
      let next : Fin m × Side := (dual m).edge x
      ensure (prev != next && ((dual m).target x).val == ((reverse m).target x).val)
        "retain parallel edge identity"
  let mapNode : Fin 2 → Fin 3 := fun x => ⟨x.val, by omega⟩
  let hops : Hom (.ring 2) (.flat 3) :=
    ⟨mapNode, fun e =>
      (direct (mapNode ((ring 2).src e)) (2 : Fin 3)).append
        (direct (2 : Fin 3) (mapNode ((ring 2).dst e)))⟩
  let _ : DecidableEq (flat 3).Node := inferInstanceAs (DecidableEq (Fin 3))
  rejects (Direct.check (Placement.ofHom hops) (·.val) Fin.ext) "one-hop"
  let _ ← IO.ofExcept (Direct.check (Placement.roundRobin 2 3 (by decide)) (·.val) Fin.ext)
  let sameTag ← parseFile "examples/protocol.llo"
  let repeated ← IO.ofExcept (Protocol.bind sameTag 2)
  let expected := [2,3].flatMap fun id =>
    [0,2,4].map fun pid => Message.mk id (id-2) .next pid
  ensure ((repeated.project 0).queue .sends 1 == expected &&
    (repeated.project 1).queue .receives 0 == expected) "overlapping FIFO by ticket and source"
  let json ← IO.ofExcept (Lean.Json.parse (← IO.ofExcept (Protocol.inspect sameTag 2 0)))
  let observed ← IO.ofExcept (json.getObjValAs? Projection "projection")
  ensure (observed == repeated.project 0) "projection JSON round trip"
  rejects (Protocol.inspect sameTag 2 2) "outside MPI world"
  let mem ← parseFile "examples/cotangent.llo"
  let epochs ← IO.ofExcept (Protocol.bind mem 3)
  let premature : LocalStep → LocalStep := fun step => match step with
    | .memory (.close id false) => .memory (.close id true)
    | other => other
  ensure (!epochs.accepts (fun r =>
    let localPlan := epochs.project r
    { localPlan with steps := localPlan.steps.map premature })) "unanimous incorrect commit"
  IO.println "FinSystem protocol, collective order and projection agreement passed"

private def epochValue (k : Window.Key) : UInt64 :=
  match k.1 with
  | 6 | 7 => 7
  | 8 => 11
  | 10 => 97
  | 15 => 18446744073709551615
  | _ => 0

-- Derive the expected keys from the example, independently of packing,
-- window descriptors and the schedule builder.
private def epochKeys (i through : Nat) : List Window.Key := Id.run do
  let mut ks := []
  if through ≥ 13 then
    if 1 ≤ i && i < 6 then
      for pid in [:5] do ks := (6, pid) :: (7, pid) :: ks
    if 3 ≤ i then ks := (8, 4) :: ks
  if through ≥ 16 && 2 ≤ i && i < 5 then ks := (15, 0) :: ks
  return ks

private def corruptSchedule {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {ops : Array Op}
    (s : Window.Schedule d ops) : IO Unit := do
  let check := Window.Schedule.check (d := d) ops
  let change := fun (f : Window.Handle d → Window.Handle d) =>
    s.epochs.map fun e => { e with loans := e.loans.map f }
  -- Both issues have identical values. Replacing one by the other preserves
  -- all numeric results, the site count and every fragment acknowledgement.
  rejects (check (change fun h => if h.id == 2 then { h with sites := [6,6] } else h))
    "window accesses"
  rejects (check (change fun h => if h.id == 2 then { h with sites := [7] } else h))
    "window accesses"
  rejects (check (change fun h => if h.id == 2 then { h with sites := [7,6] } else h))
    "does not match"
  rejects (check (change fun h => if h.id == 3 then { h with closed := 13 } else h))
    "does not match"
  rejects (check (s.epochs.map fun e => if e.group == 2 then { e with commit := 9 } else e))
    "does not match"
  rejects (check (s.epochs.map fun e => { e with loans := e.loans.filter (·.id != 5) }))
    "window opens"
  rejects (check (s.epochs ++ s.epochs)) "duplicate window epoch"
  rejects (Window.Schedule.check (ops.set! 0 (.memory (.alloc ⟨0, 8, 0, 8, false, none⟩))) s.epochs)
    "allocation mismatch"
  for invalid in [MemoryOp.add 2 (.one 0) (.lit 7), .add 3 .all (.lit 7), .put 2 7] do
    rejects (Window.Schedule.check (ops.set! 6 (.memory invalid)) s.epochs) "does not match"
  ensure (s.accepts s.project) "canonical window family"
  ensure (!s.accepts fun r =>
    let q := s.project r
    match q.transfers with
    | x :: _ :: xs => { q with transfers := x :: x :: xs }
    | _ => q) "same-length duplicate transfer"
  ensure (!s.accepts fun r =>
    let q := s.project r
    { q with transfers := q.transfers.map fun x =>
        if x.handle == 2 then { x with sites := [6,6] } else x })
    "rank agreement cannot hide changed contribution identities"
  ensure (!s.accepts fun r =>
    let q := s.project r
    { q with controls := q.controls.filter fun c => match c.call.phase with
      | .fenced .. => false | _ => true }) "missing RMA fence"

private def testRepackedWindow : IO Unit := do
  -- Move PID 0 to rank 2, leave rank 1 empty and colocate four writers.
  let p ← parseFile "examples/cotangent.llo"
  let host : (ring 5).Node → Fin 3 := fun pid => if pid.val == 2 then 0 else 2
  let _ : DecidableEq (flat 3).Node := inferInstanceAs (DecidableEq (Fin 3))
  let d ← IO.ofExcept (Protocol.Direct.check (Placement.ofHom (toFlat host)) (·.val) Fin.ext)
  let (_, s) ← IO.ofExcept (Storage.commands p d)
  let snapshot := fun k : Window.Key => if k.1 == 5 then k.2.toUInt64 else 2
  let words := Storage.cells (Storage.shards d.placement.toHom 6)
  ensure (words == [(2,0),(2,1),(2,2),(0,0),(2,3),(2,4)]) "uneven alternate packing"
  ensure ((s.project 1).transfers.isEmpty && !(s.project 1).controls.isEmpty)
    "unused interior rank"
  ensure (words.all fun a => (s.received 1 8 a).isEmpty) "no premature snapshots"
  ensure (words.map (fun a => s.applyTo (Window.visible 1 9) a snapshot 0) ==
    [10,10,12,12,2,2]) "field captured before release on non-cyclic placement"

private def testWindowProtocol : IO Unit := do
  testRepackedWindow
  let p ← parseFile "examples/epochs.llo"
  for n in [1,2,3,5,7] do
    let plan ← IO.ofExcept (Protocol.bind p n)
    let d := plan.transport
    let (_, s) ← IO.ofExcept (Storage.commands p d)
    ensure (s.epochs.map (·.commit) == [11,13,16,19,23]) "independent commit boundaries"
    ensure (s.batches.map (·.id) == [4,2,3,5,6,7,9]) "handle order at last close"
    let words := Storage.cells (Storage.shards d.placement.toHom 7)
    ensure (words.length == 7 && decide words.Nodup) "seven distinct owner addresses"
    let mut values := #[]
    for a in words, i in [:words.length] do
      for through in [9,11,12,13,15,16,25] do
        let actual := s.received 0 through a
        let expected := epochKeys i through
        ensure (actual.length == expected.length && expected.all (fun k => actual.count k == 1))
          s!"lost or duplicated contribution at size {n}, index {i}, step {through}"
        let value := s.applyTo (Window.visible 0 through) a epochValue 6
        ensure (value == 6 + Window.sumKeys epochValue actual) "initial value and modular regrouping"
      let logical := Window.logicalKeys p.program.ops (List.range 5) 0 i
      let le := fun x y : Window.Key => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)
      ensure (logical.mergeSort le == (s.received 0 p.program.ops.size a).mergeSort le)
        "source multiset and completed trace"
      values := values.push (s.applyTo (Window.visible 0 16) a epochValue 0)
    ensure (values == #[0,70,69,80,80,81,11]) "overlap, equal sites and a new epoch"
    for a in Storage.cells (Storage.shards d.placement.toHom 2) do
      ensure ((s.received 1 10 a).isEmpty && s.received 1 11 a == [(10,1)] &&
        s.received 1 25 a == [(10,1)]) "region isolation at the same physical offset"
    ensure ((s.received 0 25 (n,0)).isEmpty && (s.received 0 25 (0,7)).isEmpty)
      "no out-of-allocation deliveries"
    for r in List.finRange n do
      let localMoves := (s.project r).transfers
      let controls := s.controls r
      ensure (controls.map (·.call) == s.rounds.map (·.call)) "window collective order"
      if r.val ≥ 5 then
        ensure (localMoves.isEmpty && !controls.isEmpty && controls.all (·.amount == 0))
          "idle rank has no payload and still participates in rendezvous"
      for peer in List.finRange n do
        if r != peer then
          ensure (Window.Transfer.outgoing localMoves peer ==
            Window.Transfer.incoming (s.project peer).transfers r) "peer FIFO through repeated uses"
      for x in localMoves do
        ensure (x.path.edges.length == (if x.source == x.target then 0 else 1)) "direct path"
        if x.right.group?.isSome then
          ensure (x.target == x.owner && x.owner.val == x.ownerPid % n &&
            x.route == (if x.source == x.target then .localView else .messages))
            "partials flow to the owner"
        else ensure (x.source == x.owner) "read flows from the owner"
    let baseline ← IO.ofExcept (Reference.run p n)
    ensure (baseline.map (·.result) == #[391,194]) "independent epoch interpreter"
    if n == 3 then corruptSchedule s
    if n == 1 then ensure s.rounds.isEmpty "fully local ordinary storage"
    if n == 7 then
      ensure (!s.accepts fun r => if r.val == 6 then ⟨[], []⟩ else s.project r)
        "empty fiber cannot skip collective participation"
    for round in s.rounds do
      if let .acknowledge k := round.call.phase then
        ensure (((List.finRange n).map round.amount).sum == k) "owner fragment acknowledgement"
  let shared ← parseFile "examples/shared.llo"
  let layout ← IO.ofExcept (Protocol.bind shared 3)
  let (_, mapped) ← IO.ofExcept (Storage.commands shared layout.transport #[0,0,0])
  ensure ((mapped.controls 0).map (·.call.step) == [3,4,5,6,7,9] &&
    (mapped.controls 0).all (·.call.phase == .syncDomain)) "shared window synchronization"
  let (_, messages) ← IO.ofExcept (Storage.commands shared layout.transport #[0,1,2])
  ensure ((messages.controls 1).map (·.call.step) == [5,9]) "remote fallback keeps arena sync"
  for x in messages.transfers do
    if x.right == .write then ensure (x.target == x.owner) "put targets the owner"
    if x.source != x.target then ensure (x.route == .messages) "cross-domain messages"
  rejects (Window.inspect p 2 2) "outside MPI world"
  -- A very large logical allocation must never be expanded by the checker.
  let huge ← IO.ofExcept (compile "define llo @boot() {
%x = alloc i64 1099511627776 across all
%w = borrow.window add %x on all
window.add i64 1 to %w
close %w
release %x
ret void
}")
  let _ ← IO.ofExcept (emit huge 2 0)
  IO.println "Window routes, exact owner delivery and epoch certificates passed"

open Window.Native in
private def testNativeTrace : IO Unit := do
  let p ← parseFile "examples/epochs.llo"
  let plan ← IO.ofExcept (Protocol.bind p 3)
  let (_, s) ← IO.ofExcept (Storage.commands p plan.transport)
  let inputs ← IO.ofExcept (Reference.windowInputs p 3)
  let prediction ← IO.ofExcept (expected s inputs #[])
  let streams ← (List.finRange 3).mapM fun r => IO.ofExcept (prediction r)
  let actual := fun r : Fin 3 => streams[r.val]?.getD #[]
  let _ ← IO.ofExcept (Window.Native.verify s inputs #[] actual)
  let o := decode actual
  ensure (o.issues.length == 13 && o.updates.length == 21) "snapshot and update count"
  ensure ((o.keysAt 0 12 (1,1)).isEmpty && (o.keysAt 0 13 (1,1)).length == 11)
    "owner update waits for the last close"
  ensure (o.deltasAt 0 16 (1,1) == [70,11,0,18446744073709551615])
    "overlap, unused window and next epoch"
  ensure (chunks 3 0 == [] && chunks 7 65536 == [(7,65536)] &&
    chunks 9 131073 == [(9,65536),(65545,65536),(131081,1)]) "MPI chunk boundaries"
  -- Test the certificates independently of the first, exact comparison.
  let replace := fun (f : Issue → Issue) => checkCoverage s inputs { o with issues := o.issues.map f }
  rejects (replace fun x => if x.key == (7,1) then { x with key := (6,1) } else x)
    "missing or extra snapshots"
  rejects (replace fun x => { x with value := x.value + 1 }) "wrong handle or value"
  let update := fun (f : Update → Update) =>
    checkCoverage s inputs { o with updates := o.updates.map f }
  rejects (update fun u => { u with stamp := { u.stamp with address := (0,0) } }) "multiset"
  rejects (update fun u => { u with stamp := { u.stamp with step := u.stamp.step-1 } }) "multiset"
  rejects (update fun u => { u with result := u.result + 1 }) "wrong owner sum"
  rejects (update fun u => { u with delta := u.delta + 1, result := u.result + 1 }) "wrong owner sum"
  let remove := fun (kind : String) (r : Fin 3) => (actual r).filter (·.kind != kind)
  rejects (checkAlignment s (remove "fence-open")) "collective"
  let wrongCount := fun (r : Fin 3) => (actual r).map fun e =>
    if r.val == 0 && e.kind == "ack" then { e with args := e.args.set! 0 99 } else e
  rejects (checkAlignment s wrongCount) "collective"
  rejects (checkAlignment s (remove "get")) "active accesses"
  rejects (checkAlignment s (remove "send")) "packet headers"
  let altered := fun (r : Fin 3) => (actual r).map fun e =>
    if r.val == 1 && e.kind == "data" then { e with args := #[99] } else e
  rejects (checkAlignment s altered) "message payloads"
  rejects (compareRun s inputs #[] altered) "rank 1 event"
  rejects (checkDelivery s inputs altered) "projected source fiber"
  rejects (checkDelivery s inputs (remove "local-add")) "projected source fiber"
  -- Preserve global snapshot identity and multiplicity, but exchange the
  -- recorded source ranks of two equal-valued contributions.
  let misplaced := fun (r : Fin 3) => (actual r).map fun e =>
    if e.kind == "snapshot" && e.step == 6 && e.args[0]?.getD 5 < 2 then
      { e with args := e.args.set! 0 (1 - r.val) } else e
  let _ ← IO.ofExcept (checkCoverage s inputs (decode misplaced))
  rejects (checkDelivery s inputs misplaced) "projected source fiber"
  let checked ← IO.ofExcept (certify p #[] actual)
  ensure (checked.schedule.batches.length == 7) "checked run retains its own schedule"
  rejects (certify p #[0,0,0] actual) "domain map length"
  -- Also exercise the offline domain map for two noncontiguous shared domains.
  let shared ← parseFile "examples/shared.llo"
  let sys ← IO.ofExcept (Protocol.bind shared 3)
  let domains := #[0,1,0]
  let (_, mixed) ← IO.ofExcept (Storage.commands shared sys.transport domains)
  let refs ← IO.ofExcept (Reference.windowInputs shared 3)
  let preds ← IO.ofExcept (expected mixed refs domains)
  let runs ← (List.finRange 3).mapM fun r => IO.ofExcept (preds r)
  let family := fun r : Fin 3 => runs[r.val]?.getD #[]
  let _ ← IO.ofExcept (certify shared domains family)
  rejects (certify shared #[0,2,0] family) "invalid domain leader"
  rejects (certify shared #[0,0,1] family) "invalid domain leader"
  IO.println "Window replay, projected MPI channels and owner evidence passed"

open Protocol.Native in
private def testNativeProtocol : IO Unit := do
  let p ← parseFile "examples/protocol.llo"
  let plan ← IO.ofExcept (Protocol.bind p 2)
  let inputs ← IO.ofExcept (Reference.protocolInputs p 2)
  let streams ← (List.finRange 2).mapM fun r => IO.ofExcept (expected plan inputs r)
  let actual := fun r : Fin 2 => streams[r.val]?.getD #[]
  let run ← IO.ofExcept (certify p actual)
  ensure (ids run.plan == List.range 7) "logical PIDs independent of rank count"
  ensure ((recvQueue (actual 0) 1).map (·.ticket) == [2,2,2,3,3,3]) "post order"
  ensure ((completed (actual 0) 1).map (·.header.message.ticket) == [3,3,3,2,2,2])
    "consumption order is independent of same-tag post order"
  ensure ((arrivals actual 2).length == 7 && (arrivals actual 2).countP (·.remote) == 6)
    "local wraparound and remote hops"
  ensure (joins (actual 0) 2 == [(4,7)] && joins (actual 1) 3 == [(3,7)]) "wait membership"
  ensure (partialValues actual 4 == [15,6] && partialValues actual 5 == [415,306] &&
    located actual "root" 5 == [(0,0,721)]) "partial sums and owner"
  -- Exercise the independent proof-producing checks even when exact replay
  -- would reject the stream before reaching them.
  let remove := fun (kind : String) (r : Fin 2) => (actual r).filter (·.kind != kind)
  rejects (checkAlignment plan (remove "isend")) "exchange posts"
  rejects (checkAlignment plan (remove "irecv")) "exchange posts"
  rejects (checkAlignment plan (remove "join")) "World calls"
  rejects (checkAlignment plan (remove "reduce")) "World calls"
  for kind in ["copy", "received", "join", "published", "term", "reduce", "root"] do
    rejects (checkFields plan inputs (remove kind)) "logical fields"
  let change := fun (kind : String) (index v : Nat) (r : Fin 2) => (actual r).map fun e =>
    if r.val == 1 && e.kind == kind then { e with args := e.args.set! index v } else e
  let changed := change "received" 7 99
  rejects (compareRun plan inputs changed) "rank 1 event"
  rejects (checkAlignment plan changed) "exchange posts"
  rejects (checkFields plan inputs changed) "logical fields"
  rejects (checkFields plan inputs (change "term" 1 1)) "logical fields"
  rejects (checkFields plan inputs (change "reduce" 3 0)) "logical fields"
  rejects (checkFields plan inputs (change "join" 2 1)) "logical fields"
  let extra := fun (r : Fin 2) =>
    if r.val == 0 then actual r else (actual r).push ⟨"root", 11, 5, #[0,721]⟩
  rejects (checkFields plan inputs extra) "logical fields"
  -- Per-rank attribution is required even when the modular total is unchanged.
  let swapped := fun (r : Fin 2) => (actual r).map fun e =>
    if e.kind == "reduce" && e.handle == 4 then
      { e with args := e.args.set! 3 (if r.val == 0 then 6 else 15) } else e
  let _ ← IO.ofExcept (checkAlignment plan swapped)
  rejects (checkFields plan inputs swapped) "logical fields"
  IO.println "Exchange post order, delivery, wait membership and reduction evidence passed"

open Protocol.Native in
private def testFieldAdd : IO Unit := do
  let text := "system @s = ring 3
define llo @boot() {
  %g = spawn @identity(i64 18446744073709551615) on all
  %a = wait %g
  %t = iexchange i64 %a to next
  %b = field.add i64 %a, %a
  %c = wait %t
  %d = field.add i64 %b, %c
  print i64 %d
  print i64 %a
  ret void
}"
  for (v, reason) in [("%g", "consumed by wait"), ("%t", "live field")] do
    rejects (compile (text.replace "%a, %a" s!"%a, {v}")) reason
  rejects (compile (text.replace "print i64 %d" "release %d\n%e = field.add i64 %d, %b")) "released"
  rejects (compile (text.replace "%d = field.add i64 %b, %c"
    "%s = reduce.add i64 %b\n%d = field.add i64 %s, %c")) "two full fields"
  let p ← IO.ofExcept (compile text)
  let out ← IO.ofExcept (Reference.run p 4)
  ensure (out.map (·.result) == Array.replicate 3 18446744073709551613 ++
    Array.replicate 3 18446744073709551615) "field.add wrapping and preserved inputs"
  let plan ← IO.ofExcept (Protocol.bind p 4)
  let inputs ← IO.ofExcept (Reference.protocolInputs p 4)
  let streams ← (List.finRange 4).mapM fun r => IO.ofExcept (expected plan inputs r)
  let actual := fun r : Fin 4 => streams[r.val]?.getD #[]
  let _ ← IO.ofExcept (certify p actual)
  let corrupt := fun r : Fin 4 => (actual r).map fun e =>
    if e.kind == "published" && e.handle == 3 then { e with args := e.args.set! 1 42 } else e
  rejects (checkFields plan inputs corrupt) "logical fields"
  IO.println "Pointwise addition, wrapped arithmetic and observed field sums passed"

open Protocol.Native in
private def testFloating : IO Unit := do
  let p ← parseFile "examples/floating.llo"
  ensure ((← IO.ofExcept (CheckedProgram.decode p.encode)).program == p.program) "typed image"
  ensure ((← IO.ofExcept p.program.siteTypes) ==
    #[.f32, .f32, .f32, .f32, .f64, .f64, .f32, .f64, .f64]) "ticket and result types"
  let p ← IO.ofExcept (p.configure (some "2,0,0,2") none none)
  ensure ((← IO.ofExcept (Reference.run p 3)) ==
    #[⟨2, 0, 5, 0x4044000000000000, .f64⟩, ⟨2, 0, 8, 0x4041000000000000, .f64⟩])
    "widened dot products before and after exchange"
  let plan ← IO.ofExcept (Protocol.bind p 3)
  let inputs ← IO.ofExcept (Reference.protocolInputs p 3)
  let streams ← (List.finRange 3).mapM fun r => IO.ofExcept (expected plan inputs r)
  let actual := fun r : Fin 3 => streams[r.val]?.getD #[]
  let _ ← IO.ofExcept (certify p actual)
  ensure ((actual 1).countP (·.kind == "fp-stage") == 4 &&
    (actual 1).all (fun e => !["fp-add", "fp-term", "root"].contains e.kind)) "idle rank"
  ensure ((fpAdds (actual 2) 5).map (fun e => (e.stride, e.left, e.right)) == [(1,0,1), (2,0,2)])
    "PID 0 combines its two subtrees on rank 2"
  let remove := fun (kind : String) (r : Fin 3) => (actual r).filter (·.kind != kind)
  for kind in ["fp-stage", "fp-irecv", "fp-isend", "fp-received", "fp-completed"] do
    rejects (checkAlignment plan (remove kind)) "pairwise reduction"
  for kind in ["fp-term", "fp-add", "root", "published"] do
    rejects (checkFields plan inputs (remove kind)) "logical fields"
  let corrupt := fun (kind : String) (index value : Nat) (r : Fin 3) => (actual r).map fun e =>
    if e.kind == kind then { e with args := e.args.set! index value } else e
  rejects (checkAlignment plan (corrupt "fp-received" 8 0)) "between peers"
  -- Identically corrupted endpoints agree with each other but disagree
  -- with the right operand in the receiving owner's arithmetic record.
  let wrong := fun (r : Fin 3) => (actual r).map fun e =>
    if e.kind == "fp-isend" || e.kind == "fp-received" then
      { e with args := e.args.set! 8 0 } else e
  let _ ← IO.ofExcept (checkAlignment plan wrong)
  rejects (checkFields plan inputs wrong) "logical fields"
  rejects (checkAlignment plan (corrupt "fp-stage" 1 1)) "stages"
  rejects (checkAlignment plan (corrupt "received" 7 0x100000000)) "exchange"
  rejects (checkFields plan inputs (corrupt "fp-add" 5 0)) "logical fields"
  rejects (compareRun plan inputs (corrupt "fp-add" 2 42)) "right expected"
  -- The same input order must work without an identity, associativity
  -- or commutativity, including an unpaired last element in an odd row.
  for n in [0, 1, 3, 4, 5, 8, 31] do
    let leaves := (List.range n).map (fun i => [i])
    ensure (Butterfly.reduce (· ++ ·) leaves.toArray ==
      (if n == 0 then none else some (List.range n))) s!"leaf order, n={n}"
  let f := FPOp.add.eval .f32
  let a := 0x4c000000
  let b := 0xcc000000
  let one := 0x3f800000
  ensure (Butterfly.reduce f #[a, one, b, one] == some 0 &&
    f (f (f a one) b) one == one && f (f a b) (f one one) == 0x40000000) "rounding order"
  ensure (Butterfly.reduce f #[a, b, one] == some one &&
    Butterfly.reduce f #[one, a, b] == some 0) "exchange changes the order of the leaves"
  ensure (Butterfly.reduce f #[0xffa12345] == some 0xffa12345 &&
    Butterfly.reduce f #[0xffa12345, 0] == some 0x7fc00000) "copy and arithmetic NaNs"
  let x := 9007199791611905
  ensure (castWord .i64 .f32 x == 0x5a000001 &&
    castWord .f64 .f32 (castWord .i64 .f64 x) == 0x5a000000) "single rounding of uitofp"
  IO.println "Floating-point bits, ordered butterfly, placement and observed arithmetic passed"

private def testCombinedTrace : IO Unit := do
  let p ← parseFile "examples/mixed.llo"
  let plan ← IO.ofExcept (Protocol.bind p 3)
  let (_, schedule) ← IO.ofExcept (Storage.commands p plan.transport)
  let values ← IO.ofExcept (Reference.protocolInputs p 3)
  let memory ← IO.ofExcept (Reference.windowInputs p 3)
  let predicted ← IO.ofExcept (Window.Native.expected schedule memory #[])
  let ps ← (List.finRange 3).mapM fun r => IO.ofExcept (Protocol.Native.expected plan values r)
  let ws ← (List.finRange 3).mapM fun r => IO.ofExcept (predicted r)
  let protocol := fun r : Fin 3 => ps[r.val]?.getD #[]
  let windows := fun r : Fin 3 => ws[r.val]?.getD #[]
  let _ ← IO.ofExcept (CombinedTrace.checkLinks p protocol windows)
  ensure ((CombinedTrace.snapshots windows 7 4).length == 5) "one window contribution per PID"
  -- Preserve the PID/value pairs and totals while misattributing the rank.
  let shifted := fun r : Fin 3 => windows (r + 1)
  rejects (CombinedTrace.checkLinks p protocol shifted) "published process fields"
  let missing := fun r : Fin 3 => (protocol r).filter fun e => e.kind != "published"
  rejects (CombinedTrace.checkLinks p missing windows) "published process fields"
  IO.println "Exchange publications agree with Window snapshots"

open Lifetime in
private def testLifetime : IO Unit := do
  -- Check each physical dependency even when the abstract World observes
  -- no new start or completion at this point.
  let field : List Change := [.take .jit [], .take .workers [.jit],
    .take (.field 0) [.workers], .take (.group 1) [.workers],
    .take (.reader 1) [.field 0, .group 1], .take (.request 1 0) [.reader 1]]
  ensure (replay [] field).isSome "live exchange"
  for x in [Change.give (.reader 1), .give (.field 0), .give (.group 1), .give .workers,
            .give .jit, .take (.group 1) [], .use (.field 2), .drain, .finalize true] do
    ensure (replay [] (field ++ [x])).isNone "invalid release, alias or shutdown"
  let done := field ++ [.give (.request 1 0)]
  let fp : List Change := [.take .jit [], .take .workers [.jit],
    .take (.fpBuffers 9 1) [.workers], .take (.fpRequest 9 1 0) [.fpBuffers 9 1]]
  ensure (replay [] fp).isSome "outstanding butterfly request"
  for x in [Change.give (.fpBuffers 9 1), .give (.fpRequest 9 2 0), .give (.request 9 0)] do
    ensure (replay [] (fp ++ [x])).isNone "stage buffers, stride and request identity"
  ensure (replay [] (fp ++ [.give (.fpRequest 9 1 0), .give (.fpBuffers 9 1)])).isSome
    "retire requests before reusing stage buffers"
  ensure (replay [] (done ++ [.give (.field 0)])).isNone "Testall does not return the read loan"
  ensure (replay [] (done ++ [.give (.reader 1), .give (.group 1), .drain, .give (.field 0),
    .give .workers, .finalize true, .give .jit]) == some []) "field sweep and finalization"
  ensure (replay [] [.take (.lock 0) [.mapping 0]]).isNone "lock without a mapping"
  ensure (replay [] [.finalize true]).isNone "missing ORC engine"
  let p ← parseFile "examples/protocol.llo"
  let program ← IO.ofExcept (scenario p 2 #[] .success)
  let prep : Preparation := ⟨1, true, true⟩
  let streams ← (List.finRange 2).mapM fun r => IO.ofExcept (expected program r prep)
  let frames := fun r : Fin 2 => streams[r.val]?.getD #[]
  -- Each ticket has three sends and three receives on each rank.
  let retire := fun (e : Lifetime.Record) => RankTrace.Event.mk "retired" e.step e.handle #[6,1,6]
  let actual := fun r : Fin 2 => ((frames r).toList.flatMap fun e =>
    if e.kind == "waiting" && e.handle ≥ 2 then [e, retire e] else [e]).toArray
  let run ← IO.ofExcept (certify p .success #[] actual)
  ensure (unanimous run.prep && observed (actual 1) == p.program.lifecycle) "World projection"
  rejects (certify p .success #[] frames) "unbalanced"
  rejects (certify p .rejected #[] actual) "local votes"
  let mutate := fun (kind : String) (index value : Nat) => (actual 0).map fun e =>
    if e.kind == kind then { e with args := e.args.set! index value } else e
  rejects (check p .success (mutate "init" 2 0)) "thread mismatch"
  rejects (check p .success (mutate "finalize" 1 0)) "thread mismatch"
  rejects (check p .success (mutate "retired" 1 0)) "retirement"
  rejects (check p .success (mutate "retired" 2 5)) "retirement"
  rejects (check p .success (mutate "read-loan" 1 2)) "Access"
  rejects (check p .success (mutate "read-return" 1 1)) "Access"
  let wrongId := (actual 0).map fun e =>
    if e.kind == "waited" && e.handle == 3 then {e with handle := 2} else e
  ensure (observed wrongId == observed (actual 0)) "counts cannot identify a duplicate wait"
  rejects (check p .success wrongId) "logical ticket"
  let outstanding := tickets [] ((actual 0).toList.takeWhile (·.kind != "read-return"))
  ensure (outstanding == some [.group 3, .group 2]) "MPI retirement preserves both logical loans"
  rejects (check p .success ((actual 0).filter (·.kind != "finalized"))) "World lifecycle"
  let plan ← IO.ofExcept (Protocol.bind p 2)
  let inputs ← IO.ofExcept (Reference.protocolInputs p 2)
  let proto ← IO.ofExcept (Protocol.Native.expected plan inputs 0)
  let connect := fun life => CombinedTrace.checkResources proto #[] life
  let _ ← IO.ofExcept (connect (actual 0))
  rejects (connect (mutate "request" 2 0)) "exchange posts"
  rejects (connect (frames 0)) "consumed and retired"
  let close : Record := ⟨"closed-window", 16, 8, #[0]⟩
  let ack : Record := ⟨"committed", 19, 8, #[1, 4, 10]⟩
  rejects (connect ((actual 0).push close)) "Window closes"
  rejects (connect ((actual 0).push ack)) "Window controls"
  let earlySource := (← IO.FS.readFile "examples/protocol.llo").replace "  %right = wait %second"
    "  %c = spawn @identity(i64 %pid) on all\n  %z = wait %c\n  %right = wait %second"
  let early ← IO.ofExcept (compile earlySource)
  let compiled ← IO.ofExcept (scenario early 2 #[] .success)
  let base ← (List.finRange 2).mapM fun r => IO.ofExcept (expected compiled r prep)
  let progress := fun (k : Nat) (r : Fin 2) => ((base[r.val]?.getD #[]).toList.flatMap fun e =>
    if e.kind == "waiting" && e.handle == 4 then
      [e, ⟨"retired", e.step, 2, #[6,0,6]⟩, ⟨"retired", e.step, k, #[6,0,6]⟩]
    else [e]).toArray
  let _ ← IO.ofExcept (certify early .success #[] (progress 3))
  rejects (certify early .success #[] (progress 2)) "unbalanced"
  let started ← IO.ofExcept (Protocol.bind early 2)
  let values ← IO.ofExcept (Reference.protocolInputs early 2)
  let proc ← IO.ofExcept (Protocol.Native.expected started values 0)
  let _ ← IO.ofExcept (CombinedTrace.checkResources proc #[] (progress 3 0))
  rejects (CombinedTrace.checkResources proc #[] (progress 2 0)) "consumed and retired"
  let rejection ← IO.ofExcept (scenario p 2 #[] .rejected)
  let states ← (List.finRange 2).mapM fun r =>
    IO.ofExcept (expected rejection r ⟨1, r.val == 1, r.val == 1⟩)
  let rejected := fun r : Fin 2 => states[r.val]?.getD #[]
  let _ ← IO.ofExcept (certify p .rejected #[] rejected)
  rejects (certify p .success #[] rejected) "local votes"
  let withoutJit := fun r : Fin 2 => (rejected r).filter (·.kind != "jit-open")
  rejects (certify p .rejected #[] withoutJit) "rank 1"
  IO.println "Lifetime dependencies, CPU progress, quiescence and coordinated rejection passed"

private def testHosts : IO Unit := do
  let bytes := fun (kind s : String) => RankTrace.Event.mk kind 0 0 (s.toUTF8.data.map UInt8.toNat)
  let profile := fun (name boot : String) => #[bytes "processor" name, bytes "hostname" name,
    bytes "boot" boot, bytes "library" "MPI 5.0", bytes "fi-provider" "tcp"]
  let bootA := "aa000000-0000-4000-8000-000000000001"
  let bootB := "20000000-0000-4000-8000-000000000002"
  let a := profile "a" bootA
  let b := profile "b" bootB
  let observed := fun r : Fin 3 => if r.val < 2 then a else b
  let mixed ← IO.ofExcept (Host.certify true #[0,0,2] observed)
  let tags := fun (r : Fin 3) => [r.val, r.val + 10]
  ensure (mixed.boots == [bootA, bootB] && mixed.batches tags == [[0,10,1,11], [2,12]])
    "group ranks and preserve rank-local order"
  let keys := fun (_ : Fin 3) => [(0, 0), (1, 0)]
  ensure (mixed.atRank keys 1 (mixed.host 0) == [(0, 0), (1, 0)] &&
          mixed.atRank keys 1 (mixed.host 2) == []) "same offsets, distinct physical owners"
  let interleaved ← IO.ofExcept (Host.certify true #[0,1,0]
    (fun r : Fin 3 => if r.val == 1 then b else a))
  ensure (interleaved.batches tags == [[0,10,2,12], [1,11]]) "non-contiguous placement"
  let plan ← IO.ofExcept (Protocol.bind (← parseFile "examples/multihost.llo") 3)
  let byHost := plan.transport.placement.comp mixed.ranks
  let pids := (List.finRange mixed.boots.length).map fun i =>
    (byHost.fiber i).map plan.transport.index
  ensure (pids == [[0,3,1,4], [2]]) "compose PID, rank and boot placements"
  let _ ← IO.ofExcept (Host.certify false #[] observed)
  let _ ← IO.ofExcept (Host.certify true #[0,1,2] observed)
  rejects (Host.certify true #[0,0,0] observed) "domain spans"
  rejects (Host.certify true #[0,0,2] (fun _ : Fin 3 => a)) "distinct hosts"
  rejects (Host.certify false #[] (fun r : Fin 2 =>
    if r.val == 0 then a else profile "b" bootA.toUpper)) "host names"
  rejects (Host.certify false #[] (fun r : Fin 2 =>
    if r.val == 0 then a else profile "a" bootB)) "host names"
  rejects (Host.decode (profile "a" "invalid")) "boot ID"
  rejects (Host.decode (profile "a" "00000000-0000-0000-0000-000000000000")) "boot ID"
  rejects (Host.decode (a.set! 0 ⟨"processor", 0, 0, #[256]⟩)) "bytes"
  rejects (Host.decode (a.set! 1 ⟨"hostname", 0, 0, #[255]⟩)) "encoding"
  rejects (Host.decode (a.set! 0 ⟨"processor", 0, 0, #[0]⟩)) "bytes"
  rejects (Host.decode (a.set! 1 (bytes "boot" bootA))) "hostname"
  rejects (Host.decode a.pop) "incomplete"
  let access := fun (kind : String) (owner : Nat) (r : Fin 3) =>
    if r.val == 0 then #[RankTrace.Event.mk kind 5 0 #[owner, 0, 1]] else #[]
  for kind in ["load", "store"] do
    let _ ← IO.ofExcept (Host.checkAccess mixed.hosts (access kind 1))
    rejects (Host.checkAccess mixed.hosts (access kind 2)) "direct access"
    rejects (Host.checkAccess mixed.hosts (access kind 3)) "direct access"
  IO.println "Host identity, kernel separation, shared-domain placement and direct accesses passed"

private def parseControl (text : String) : IO Control.Checked := do
  let .control p ← IO.ofExcept (← parseInput text) | throw (IO.userError "expected boot graph")
  let decoded ← IO.ofExcept (Control.Checked.decode p.code.encode)
  ensure (decoded.code == p.code) "control image round-trip"
  return decoded

private def testBootEntry : IO Unit := do
  let label := fun text : String => text.replace "@boot() {\n" "@boot() {\nentry:\n"
  let dynamic := fun (text : String) => do
    let implicitBlock ← parseControl text
    let explicitBlock ← parseControl (label text)
    ensure (implicitBlock.code == explicitBlock.code) "entry label changed the graph"
    return implicitBlock
  let replica ← IO.FS.readFile "tests/fixtures/abi8-control/replica.llo"
  let simple := replica.replace "entry:\n" ""
  let p ← checkStraightLine simple
  let .llo q ← IO.ofExcept (← parseInput replica) | throw (IO.userError "expected lowered replica")
  ensure (p.encode == q.encode) "entry label changed the straight-line image"
  let released := simple.replace "  %j =" "  release %s\n  %j ="
  let scalar ← dynamic released
  ensure ((← IO.ofExcept (Control.Reference.run scalar 3)).out.map (·.result) == #[4, 4])
    "replicated scalar outlives its field"
  let fill := fun (arg : String) =>
    s!"%buf = alloc i64 4 across all\n%job = launch @fill(i64 {arg}) write %buf\n" ++
    "wait %job\n%w = borrow.window read %buf on 0\n%sum = window.sum i64 %w\n" ++
    "close %w\nprint i64 %sum\nrelease %buf\n"
  let withSum := released.replace "release %s\n" ("release %s\n" ++ fill "%s")
  let both ← dynamic withSum
  ensure ((← IO.ofExcept (Control.Reference.run both 3)).out.map (·.result) == #[16, 4, 4])
    "use a released replica's scalar for launch and spawn"
  let boot := fun body => "system @s = ring 5\ndefine llo @boot() {\n" ++ body ++ "ret void\n}"
  for (arg, expected) in [("%size", 12), ("%nodes", 20)] do
    let g ← dynamic (boot (fill arg))
    ensure ((← IO.ofExcept (Control.Reference.run g 3)).out.map (·.result) == #[expected])
      s!"uniform launch with {arg}"
  let rank := boot (fill "%rank")
  for source in [rank, label rank] do
    rejects ((← parseInput source).mapError toString) "rank-dependent worker input"
  -- Even an unused PID read needs a placement check at launch.
  let read ← dynamic (boot "%t = spawn @identity(i64 1) on 0\n%v = wait %t\n%x = extract i64 %v on 0\n")
  rejects (Control.Reference.run read 2) "rank-local extraction"
  discard <| dynamic (boot "%a = alloc.local i64 1\nrelease %a\n")
  IO.println "Implicit and explicit boot entry, replica lifetime and image compatibility passed"

private def testControl : IO Unit := do
  for width in [1:65] do
    let parse := fun s => (SSA.Text.literal width s).mapError (·.reason)
    ensure ((← IO.ofExcept (parse "-0")) == 0 && (← IO.ofExcept (parse "-00")) == 0)
      s!"negative zero at i{width}"
    let half := 2^(width-1)
    ensure ((← IO.ofExcept (parse s!"-{half}")) == half.toUInt64) s!"signed minimum at i{width}"
    rejects (parse s!"-{half + 1}") "exceeds"
    rejects (parse (toString (2*half))) "exceeds"
  let p ← parseControl (← IO.FS.readFile "examples/control-loop.llo")
  rejects (Control.Reference.run p 3 1) "instruction limit"
  let alter := fun (i : Nat) (f : Control.Block → Control.Block) =>
    Control.Checked.decode ({ p.code with blocks := p.code.blocks.modify i f }).encode
  rejects (alter 1 (fun b => {b with edges := #[]})) "inconsistent control edges"
  rejects (alter 1 (fun b => {b with actions := #[]})) "missing scalar actions"
  rejects (alter 2 (fun b => {b with edges := b.edges.map fun e =>
    {e with moves := e.moves ++ e.moves}})) "consumed twice"
  rejects (alter 2 (fun b => {b with edges := b.edges.map fun e => {e with moves := #[]}}))
    "invariant"
  rejects (alter 2 (fun b => {b with actions := b.actions.push (.resource (.print 0))}))
    "observation"
  let noBack := p.code.scalar.modify 1 fun b =>
    { b with phis := b.phis.map fun phi => {phi with inputs := phi.inputs.pop} }
  rejects (Control.Checked.decode { p.code with scalar := noBack }.encode) "phi inputs"
  let source ← IO.FS.readFile "examples/jacobi.llo"
  let split := source.replace "  wait %j"
    "  %small = icmp eq i64 %size, 1\n  br i1 %small, label %a, label %b\na:\n  wait %j\n  br label %end\nb:\n  wait %j\n  br label %end\nend:"
  let stencil ← parseControl split
  for i in [1, 2] do
    let changed := stencil.code.blocks.modify i fun b =>
      {b with actions := b.actions.filter fun a => !(a matches .resource (.memory (.finishRead ..)))}
    rejects (Control.Checked.decode {stencil.code with blocks := changed}.encode) "stencil"
  let choice ← parseControl (← IO.FS.readFile "examples/choices.llo")
  let a ← IO.ofExcept (Control.Reference.run choice 4)
  let b ← IO.ofExcept (Control.Reference.run choice 4 (reverseDelivery := true))
  ensure (a.events == b.events && a.out == b.out && a.path.program == b.path.program)
    "receipt order cannot affect continuation"
  let d : Control.Rights.Notice := ⟨5, 7, 3, 1⟩
  let receive := fun r => Control.Rights.Receipt.mk d r
  let resume := Control.Rights.resume d [0, 2]
  ensure (resume [receive 0] == none && resume [receive 2, receive 0] == some (8, 1))
    "no early continuation"
  ensure (resume [receive 0, receive 0] == none && resume [receive 1, receive 2] == none &&
    resume [⟨{d with generation := 6}, 0⟩, receive 2] == none &&
    resume [⟨{d with value := 0}, 0⟩, receive 2] == none) "rights use exact delivery identities"
  let spin : SSA.Graph := #[⟨#[], #[], .jump 1⟩, ⟨#[], #[], .jump 1⟩]
  discard <| IO.ofExcept (SSA.validate spin)
  rejects (SSA.run spin 0 3) "instruction limit"
  let swap : Array SSA.Phi :=
    #[⟨0, .int 64, #[(1, .reg 1)]⟩, ⟨1, .int 64, #[(1, .reg 0)]⟩]
  ensure ((← IO.ofExcept (SSA.enter swap 1 #[12, 23])) == #[23, 12]) "parallel phi swap"
  IO.println "Control image, back-edge loans, linear receipts, simultaneous phi and fuel passed"

private def testLLO1 : IO Unit := do
  let sample ← IO.FS.readFile "examples/llo1-step.llo"
  let admit := fun text => (LLO1.parse text >>= LLO1.check).mapError toString
  let src ← IO.ofExcept ((LLO1.parse sample).mapError toString)
  let image ← IO.ofExcept (LLO1.Image.decode src.image.encode)
  let p ← IO.ofExcept ((LLO1.check {image}).mapError toString)
  rejects (LLO1.prepare image.encode.toUTF8 1 0 1 2 "") "Runtime version"
  rejects (LLO1.prepare image.encode.toUTF8 1 0 2 1 "") "LLO generation"
  rejects (LLO1.prepare (image.encode.toUTF8.push 255) 1 0 1 1 "") "invalid UTF-8 in Image"
  for size in [1, 3] do
    ensure ((← IO.ofExcept (LLO1.runReference p size [])).results == #[4]) "LLO 1 reference result"
  let parameterized := sample.replace "@run() system 2" "@run(i64 %P) system %P"
  let dynamic ← IO.ofExcept (admit (parameterized.replace "alloc i64 4" "alloc i64 %P"))
  let (logical, inputs) ← IO.ofExcept (dynamic.bind 4 ["P=8"])
  ensure (logical == 8 && inputs == #[8, 4]) "LLO 1 logical count and MPI size are distinct"
  rejects (dynamic.bind 4 ["P=8", "P=8"]) "expected one argument"
  rejects (admit (sample.replace "wait %t" "wait %t\n  wait %t")) "already waited"
  rejects (admit (sample.replace "wait %t" "release %x")) "outstanding mutable borrow"
  rejects (admit (sample.replace "release %x" "%y = alloc i64 %r")) "known at startup"
  let wrapped ← IO.ofExcept (admit (sample.replace "add i64 %index, 1" "add i64 -1, 1"))
  ensure ((← IO.ofExcept (LLO1.runReference wrapped 2 [])).results == #[0]) "LLO 1 i64 wrapping"
  let carry ← IO.ofExcept (admit (← IO.FS.readFile "examples/llo1-carry.llo"))
  let carried ← IO.ofExcept (LLO1.runReference carry 4 ["n=3"])
  ensure (carried.results == #[3, 8]) "simultaneous phi region swaps and phi ticket"
  let seq ← IO.ofExcept (admit (← IO.FS.readFile "examples/llo1-wait.llo"))
  for (order, expected) in [("1", 16), ("0", 8)] do
    let out ← IO.ofExcept (LLO1.runReference seq 3 ["a=[8]", "b=[7]", "first=" ++ order])
    ensure (out.error == some "kernel failed at wait: output index 0: load out of bounds" &&
      out.arrays[0]! == #[expected] && out.arrays[1]! == #[7]) "only successful waits publish"
  let reverse ← IO.ofExcept (admit (← IO.FS.readFile "examples/llo1-reverse.llo"))
  let rev ← IO.ofExcept (LLO1.runReference reverse 3 ["data=[3,7,4,1]"])
  ensure (rev.arrays == #[#[1,4,7,3]]) "mutable load sees the pre-launch snapshot"
  for access in ABI.Access.all do
    ensure (ABI.header.contains s!"LLVOS_ACCESS_{access.name.toUpper} {access.code}\n")
      "generated permission tag"
  IO.println "LLO 1 binding, Image re-admission, linear tickets and reference execution passed"

def main : IO Unit := do
  testLLO1
  testSystems
  testMemory
  testCompiler
  testOwnership
  testDiagnostics
  testCoTangent
  testCheckedProgram
  testBootEntry
  testControl
  testLaunch
  testGrid
  testProtocol
  testWindowProtocol
  testNativeTrace
  testNativeProtocol
  testFieldAdd
  testFloating
  testCombinedTrace
  testLifetime
  testHosts
