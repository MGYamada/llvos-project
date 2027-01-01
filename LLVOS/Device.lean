module

public import LLVOS.Specialize
public import LLVOS.Device.Contract

public section

/-! The host keeps the orchestration and its MPI/ORC callback ABI. Device
    code receives one bounded span of a checked launch at a time. -/

namespace LLVOS.Device

structure Kernel where
  id : Nat
  input : Bool
  worker : Worker

def Kernel.name (k : Kernel) : String :=
  (if k.input then "llvos_map_" else "llvos_fill_") ++ toString k.id

def Kernel.layout (k : Kernel) : Array String :=
  if k.input then #["out:ptr64", "count:u64", "input:ptr64"]
  else #["out:ptr64", "count:u64", "start:u64", "stride:u64"]

def Kernel.description (k : Kernel) : Lean.Json := Lean.Json.mkObj [
  ("kernel", .str k.name), ("arguments", Lean.toJson k.layout),
  ("access", Lean.toJson (if k.input then #["write", "read"] else #["write"])),
  ("elementBytes", .num 8), ("element", .str "i64"), ("strideBytes", .num 8),
  ("arithmetic", .str "unsigned modular"), ("tail", .str "offset < count")]

/-- Both backends take only admitted arithmetic. No raw host calls,
    shared-memory aliases, reductions or MPI callbacks enter the module. -/
def kernels (p : Program) : Except String (Array Kernel) := do
  let mut result : Array Kernel := #[]
  for op in p.ops do
    let .memory action := op | continue
    let (id, input) ← match action with
      | .launch _ _ s _ =>
        unless s.args.isEmpty do throw "explicit launch argument lists currently require the CPU backend"
        pure (s.worker, false)
      | .dispatch .. => throw "slice kernels currently require the CPU backend"
      | .stencil _ _ _ s =>
        unless s.args == #[.element] do
          throw "GPU launch supports a single element input without halos"
        pure (s.worker, true)
      | _ => continue
    if result.any (fun k => k.id == id && k.input == input) then continue
    let some w := p.workers[id]? | throw s!"missing GPU worker {id}"
    unless w.input == .i64 && w.output == .i64 && w.extra.isEmpty &&
        !w.graph?.any (·.usesFloat) && w.body.all (· matches .binary ..) do
      throw s!"GPU worker {id} requires a pure unary i64 function without floating arithmetic"
    result := result.push ⟨id, input, w⟩
  if result.isEmpty then throw "GPU execution requires an i64 bulk launch"
  return result

private def wrapper (k : Kernel) : String :=
  let signature := if k.input then "ptr addrspace(1) readonly %input" else "i64 %start, i64 %stride"
  let argument := if k.input then
      "  %src = getelementptr i64, ptr addrspace(1) %input, i64 %offset\n" ++
      "  %arg = load i64, ptr addrspace(1) %src, align 8\n"
    else
      "  %delta = mul i64 %offset, %stride\n  %arg = add i64 %start, %delta\n"
  s!"define ptx_kernel void @{k.name}(ptr addrspace(1) noalias writeonly %out, i64 %count, {signature}) " ++
    "{\nentry:\n" ++
    "  %block = call i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()\n" ++
    "  %lane = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()\n" ++
    "  %width = call i32 @llvm.nvvm.read.ptx.sreg.ntid.x()\n" ++
    "  %b = zext i32 %block to i64\n  %t = zext i32 %lane to i64\n  %w = zext i32 %width to i64\n" ++
    "  %base = mul i64 %b, %w\n  %offset = add i64 %base, %t\n" ++
    "  %active = icmp ult i64 %offset, %count\n  br i1 %active, label %work, label %exit\n" ++
    "work:\n" ++ argument ++ s!"  %value = call i64 @worker{k.id}(i64 %arg)\n" ++
    "  %dst = getelementptr i64, ptr addrspace(1) %out, i64 %offset\n" ++
    "  store i64 %value, ptr addrspace(1) %dst, align 8\n  br label %exit\nexit:\n  ret void\n}\n\n"

def nvptx (functions : Array Kernel) : String := Id.run do
  let mut ir := "target triple = \"nvptx64-nvidia-cuda\"\n\n" ++
    "declare i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()\n" ++
    "declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()\n" ++
    "declare i32 @llvm.nvvm.read.ptx.sreg.ntid.x()\n\n"
  let mut used : Std.HashSet Nat := {}
  for k in functions do
    if !used.contains k.id then
      ir := ir ++ LLVM.kernel k.id k.worker
      used := used.insert k.id
    ir := ir ++ wrapper k
  return ir

end LLVOS.Device
