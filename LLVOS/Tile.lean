module

public import LLVOS.Device

/-! CPU-only CUDA Tile IR 13.2 writer for the admitted integer subset.
    Format and opcode definitions follow the NVIDIA Tile IR specification.
    No device discovery, CUDA runtime, Python packages or native bindings. -/

namespace LLVOS.Tile

private abbrev Bytes := Array UInt8

private def le (width value : Nat) : Bytes :=
  (Array.range width).map fun i => (value >>> (8*i)).toUInt8

private def varint (n : Nat) : Bytes := Id.run do
  let mut bytes := #[]
  let mut n := n
  for _ in [:10] do
    if n < 128 then return bytes.push n.toUInt8
    bytes := bytes.push ((n % 128 + 128).toUInt8)
    n := n / 128
  return bytes

private def words (ns : List Nat) : Bytes := ns.toArray.flatMap varint

private def pad (bytes : Bytes) (alignment : Nat) : Bytes :=
  bytes ++ Array.replicate ((alignment - bytes.size % alignment) % alignment) 0xcb

private def writeSection (buf : Bytes) (kind alignment : Nat) (data : Bytes) : Bytes :=
  pad (buf.push (128 + kind).toUInt8 ++ words [data.size, alignment]) alignment ++ data

private def table (width : Nat) (entries : Array Bytes) : Bytes := Id.run do
  let mut indices := pad (varint entries.size) width
  let mut cursor := 0
  for entry in entries do
    indices := indices ++ le width cursor
    cursor := cursor + entry.size
  return indices ++ entries.flatten

private structure Module where
  -- The first two type IDs are fixed by the binary format (i1, i32).
  types : Array Bytes := #[#[0], #[3]]
  constants : Array Bytes := #[]
  names : Array Bytes := #[]
  functions : Bytes := #[]
  next : Nat := 0
  body : Bytes := #[]

private abbrev Emit := StateT Module (Except String)

private def intern (ty : Bytes) : Emit Nat := do
  let m ← get
  if let some idx := m.types.idxOf? ty then return idx
  set { m with types := m.types.push ty }
  return m.types.size

private def tile (element : Nat) (shape : List Nat := []) : Emit Nat :=
  intern (words [13, element, shape.length] ++ shape.toArray.flatMap (le 8))

private def pointer (element : Nat) : Emit Nat := intern (words [12, element])

private def beginEntry (name : String) (args : List Nat) : Emit Unit := do
  let signature ← intern (words ([16, args.length] ++ args ++ [0]))
  let m ← get
  -- Public entry, no source locations or vendor-specific optimization hints.
  let header := words [m.names.size, signature, 2, 0]
  set { m with
    names := m.names.push name.toUTF8.data, functions := m.functions ++ header
    next := args.length, body := #[] }

private def finishEntry : Emit Unit := do
  let m ← get
  let body := m.body ++ words [0x5c, 0, 0] -- return
  set { m with functions := m.functions ++ varint body.size ++ body }

private def encode (m : Module) : ByteArray := Id.run do
  let header : Bytes := #[0x7f, 84, 105, 108, 101, 73, 82, 0, 13, 2, 0, 0]
  let buf := writeSection header 2 8 (varint m.names.size ++ m.functions)
  let buf := writeSection buf 4 8 (table 8 m.constants)
  let buf := writeSection buf 5 4 (table 4 m.types)
  let buf := writeSection buf 1 4 (table 4 m.names)
  return ⟨buf.push 0⟩

private def op (args : List Nat) (results := 1) : Emit Nat := do
  let m ← get
  set { m with body := m.body ++ words args, next := m.next + results }
  return m.next

private def constant (ty : Nat) (value : Nat) (bytes := 8) : Emit Nat := do
  let data := varint bytes ++ le bytes value
  let m ← get
  let idx := m.constants.idxOf data
  if idx == m.constants.size then set { m with constants := m.constants.push data }
  op [0x10, ty, idx]

private def broadcast (elem : Nat) (shape : List Nat) (x : Nat) : Emit Nat := do
  let unit ← tile elem (List.replicate shape.length 1)
  let v ← op [0x5b, unit, x]
  op [0x0b, ← tile elem shape, v]

private def add (ty x y : Nat) : Emit Nat := op [0x03, ty, 0, x, y]
private def mul (ty x y : Nat) : Emit Nat := op [0x4e, ty, 0, x, y]

private def less (mask x y : Nat) : Emit Nat :=
  op [0x0f, mask, 2, 0, x, y] -- unsigned <

private def read (ty ptr mask : Nat) : Emit (Nat × Nat) := do
  -- Optional operand bit 2 selects the element mask. The second
  -- SSA result orders the following store inside this kernel.
  let result ← op [0x3d, ty, ← intern #[17], 4, 0, ptr, mask] 2
  return (result, result + 1)

private def write (ptr value mask : Nat) (token : Option Nat) : Emit Unit := do
  let flags := if token.isSome then 12 else 4
  discard <| op ([0x65, ← intern #[17], flags, 0, ptr, value, mask] ++ token.toList)

private def splat (elem : Nat) (n : UInt64) : Emit Nat := do
  broadcast elem [Device.width] (← constant (← tile elem) n.toNat)

private def operand (regs : Array (Option Nat)) (elem : Nat) : SSA.Value → Emit Nat
  | .reg r => do
    let some (some x) := regs[r]? | throw "unbound Tile IR register"
    return x
  | .lit n => splat elem n

private def narrow (elem ty bits x : Nat) : Emit Nat := do
  if bits == 64 then return x
  op [0x04, ty, x, ← splat elem (SSA.mask bits)]

private def signed (elem ty bits x : Nat) : Emit Nat := do
  if bits == 64 then return x
  let sign ← splat elem (SSA.signBit bits)
  let key ← op [0x6c, ty, x, sign]
  op [0x68, ty, 0, key, sign]

private def predicate : SSA.Predicate → Nat × Nat
  | .eq => (0, 0) | .ne => (1, 0)
  | .ult => (2, 0) | .ule => (3, 0) | .ugt => (4, 0) | .uge => (5, 0)
  | .slt => (2, 1) | .sle => (3, 1) | .sgt => (4, 1) | .sge => (5, 1)

/-- LLVM's arbitrary integer widths live in zero-extended i64 lanes.
    Only signed operations interpret a narrow sign bit. Truncating every
    result back to its SSA width matches the reference interpreter. -/
private def expression (elem ty mask : Nat) (regs : Array (Option Nat)) (e : SSA.Expr) :
    Emit Nat := do
  let get := operand regs elem
  match e with
  | .binary f bits a b =>
    let x ← get a
    let y ← get b
    let value ← match f with
      | .add => add ty x y
      | .sub => op [0x68, ty, 0, x, y]
      | .mul => mul ty x y
      | .band => op [0x04, ty, x, y]
      | .bor => op [0x52, ty, x, y]
      | .bxor => op [0x6c, ty, x, y]
      | .shl => op [0x60, ty, 0, x, y]
      | .lshr => op [0x61, ty, 0, x, y]
      | .ashr => do op [0x61, ty, 1, ← signed elem ty bits x, y]
    narrow elem ty bits value
  | .cmp p bits a b =>
    let (pred, sign) := predicate p
    let extend := fun x => if sign == 1 then signed elem ty bits x else pure x
    let x ← extend (← get a)
    let y ← extend (← get b)
    let bit ← op [0x0f, mask, pred, sign, x, y]
    op [0x25, ty, 0, bit]
  | .cast kind fromBits toBits a =>
    let x ← get a
    let v ← if kind == .sext then signed elem ty fromBits x else pure x
    narrow elem ty toBits v
  | .select _ c a b =>
    let bit ← op [0x0f, mask, 0, 0, ← get c, ← splat elem 1]
    op [0x5f, ty, bit, ← get a, ← get b]
  | _ => throw "Tile IR requires integer arithmetic"

private def value : Operand → SSA.Value
  | .reg n => .reg n
  | .lit x => .lit x

private def binary (f : Binary) (a b : Operand) : SSA.Expr :=
  let x := value a
  let y := value b
  match f with
  | .eq => .cmp .eq 64 x y
  | .ult => .cmp .ult 64 x y
  | .add => .binary .add 64 x y
  | .sub => .binary .sub 64 x y
  | .mul => .binary .mul 64 x y
  | .and => .binary .band 64 x y
  | .or => .binary .bor 64 x y
  | .xor => .binary .bxor 64 x y
  | .lshr => .binary .lshr 64 x y

private def arithmetic (w : Worker) (input elem ty mask : Nat) : Emit Nat := do
  if let some graph := w.graph? then
    let #[block] := graph | throw "Tile IR requires a straight-line i64 worker"
    unless block.phis.isEmpty do throw "Tile IR does not support phi nodes"
    let .ret (some result) := block.exit | throw "Tile IR requires a single return"
    let mut regs := #[some input] ++ Array.replicate block.body.size none
    for (dst, e) in block.body do
      unless dst < regs.size do throw "invalid Tile IR destination"
      regs := regs.set! dst (some (← expression elem ty mask regs e))
    return ← operand regs elem result
  let mut regs := #[some input]
  for step in w.body do
    let .binary f a b := step | throw "Tile IR requires integer arithmetic"
    regs := regs.push (some (← expression elem ty mask regs (binary f a b)))
  operand regs elem (value w.result)

private def kernel (k : Device.Kernel) : Emit Unit := do
  let elem ← intern #[4] -- i64
  let ptr ← pointer elem
  let ptr0 ← tile ptr
  let count ← tile elem
  let id ← tile 1
  let v ← tile elem [Device.width]
  let ptrs ← tile ptr [Device.width]
  let mask ← tile 0 [Device.width]
  beginEntry k.name (if k.input then [ptr0, count, ptr0] else [ptr0, count, count, count])
  let block ← op [0x30, id, id, id] 3
  let x ← op [0x25, count, 0, block]
  let base ← mul count x (← constant count Device.width)
  let i ← add v (← broadcast elem [Device.width] base) (← op [0x3a, v])
  let active ← less mask i (← broadcast elem [Device.width] 1)
  let address : Nat → Emit Nat := fun arg => do op [0x51, ptrs, ← broadcast ptr [Device.width] arg, i]
  let (input, token) ← if k.input then do
      let (x, token) ← read v (← address 2) active
      pure (x, some token)
    else do
      let start ← broadcast elem [Device.width] 2
      let stride ← broadcast elem [Device.width] 3
      pure (← add v start (← mul v i stride), none)
  let value ← arithmetic k.worker input elem v mask
  write (← address 0) value active token
  finishEntry

public def emit (kernels : Array Device.Kernel) : Except String ByteArray := do
  let (_, m) ← (kernels.forM kernel).run {}
  return encode m

end LLVOS.Tile
