module

@[expose] public section

namespace LLVOS.ABI

/-- Generation changes only on incompatible language changes. Each boundary
    advances independently, and compatible additions keep all four numbers. -/
def generation : Nat := 1
def runtime : Nat := 1
def image : Nat := 1
def trace : Nat := 1

def packed : Nat := generation * 65536 + runtime
def entry : String := s!"llvos_entry_v{generation}_{runtime}"
def imagePrefix : String := s!"LLVOS|IMAGE|{generation}|{image}|"
def embedded (name : String) : String := s!"llvos_{name}_g{generation}_i{image}_r{runtime}"

example : 0 < generation ∧ generation < 65536 ∧ 0 < runtime ∧ runtime < 65536 ∧
    0 < image ∧ image < 65536 ∧ 0 < trace ∧ trace < 65536 := by decide

-- Stable wire IDs. Never renumber or reuse a published assignment.
namespace memory
def alloc : Nat := 0
def launch : Nat := 1
def wait : Nat := 2
def borrow : Nat := 3
def read : Nat := 4
def put : Nat := 5
def add : Nat := 6
def close : Nat := 7
def free : Nat := 8
def shardSum : Nat := 9
def shardFill : Nat := 10
def startRead : Nat := 11
def stencil : Nat := 12
def finishRead : Nat := 13
def argument : Nat := 14
def dispatch : Nat := 15
def reclaim : Nat := 16
def ids : List (String × Nat) := [
  ("ALLOC", alloc),
  ("LAUNCH", launch),
  ("WAIT", wait),
  ("BORROW", borrow),
  ("READ", read),
  ("PUT", put),
  ("ADD", add),
  ("CLOSE", close),
  ("FREE", free),
  ("SHARDSUM", shardSum),
  ("SHARDFILL", shardFill),
  ("STARTREAD", startRead),
  ("STENCIL", stencil),
  ("FINISHREAD", finishRead),
  ("ARGUMENT", argument),
  ("DISPATCH", dispatch),
  ("RECLAIM", reclaim)]
example : (ids.map Prod.snd).Nodup := by decide
end memory

namespace scalar
def i64 : Nat := 0
def f32 : Nat := 1
def f64 : Nat := 2
def ids : List (String × Nat) := [
  ("I64", i64),
  ("F32", f32),
  ("F64", f64)]
example : (ids.map Prod.snd).Nodup := by decide
end scalar

namespace field
def add : Nat := 0
def mul : Nat := 1
def ids : List (String × Nat) := [
  ("ADD", add),
  ("MUL", mul)]
example : (ids.map Prod.snd).Nodup := by decide
end field

namespace operation
def spawn : Nat := 0
def wait : Nat := 1
def exchange : Nat := 2
def sum : Nat := 3
def maximum : Nat := 4
def print : Nat := 5
def release : Nat := 6
def fieldAdd : Nat := 7
def fieldMul : Nat := 8
def broadcast : Nat := 9
def control : Nat := 10
def ids : List (String × Nat) := [
  ("SPAWN", spawn),
  ("WAIT", wait),
  ("EXCHANGE", exchange),
  ("SUM", sum),
  ("MAXIMUM", maximum),
  ("PRINT", print),
  ("RELEASE", release),
  ("FIELDADD", fieldAdd),
  ("FIELDMUL", fieldMul),
  ("BROADCAST", broadcast),
  ("CONTROL", control)]
example : (ids.map Prod.snd).Nodup := by decide
end operation

namespace control
def block : Nat := 0
def edge : Nat := 1
def finish : Nat := 2
def read : Nat := 3
def print : Nat := 4
def decide : Nat := 5
def receive : Nat := 6
def argument : Nat := 7
def alloc : Nat := 8
def store : Nat := 9
def load : Nat := 10
def free : Nat := 11
def readRange : Nat := 12
def rejected : Nat := 13
def ids : List (String × Nat) := [
  ("BLOCK", block),
  ("EDGE", edge),
  ("FINISH", finish),
  ("READ", read),
  ("PRINT", print),
  ("DECIDE", decide),
  ("RECEIVE", receive),
  ("ARGUMENT", argument),
  ("ALLOC", alloc),
  ("STORE", store),
  ("LOAD", load),
  ("FREE", free),
  ("READRANGE", readRange),
  ("REJECTED", rejected)]
example : (ids.map Prod.snd).Nodup := by decide
end control

namespace access
def read : Nat := 0
def write : Nat := 1
def add : Nat := 2
def ids : List (String × Nat) := [
  ("READ", read),
  ("WRITE", write),
  ("ADD", add)]
example : (ids.map Prod.snd).Nodup := by decide
end access

namespace route
def localView : Nat := 0
def shared : Nat := 1
def rma : Nat := 2
def messages : Nat := 3
def ids : List (String × Nat) := [
  ("LOCALVIEW", localView),
  ("SHARED", shared),
  ("RMA", rma),
  ("MESSAGES", messages)]
example : (ids.map Prod.snd).Nodup := by decide
end route

def maximumBase : Nat := 3
def controlBase : Nat := 512

/-- A requirement is a pair of operation and scalar IDs. The memory
    operations occupy a disjoint range within the same Runtime ABI. -/
def memoryBase : Nat := 256
def requirement (op ty : Nat) := op * 65536 + ty

/-- CPU support is an explicit subset of the ABI registry. Adding a
    wire ID must never imply support in an existing execution backend. -/
def supported : List Nat :=
  let operations := [operation.spawn, operation.wait, operation.exchange, operation.sum,
    operation.maximum, operation.print, operation.release, operation.fieldAdd,
    operation.fieldMul, operation.broadcast, operation.control]
  let memoryOps := [memory.alloc, memory.launch, memory.wait, memory.borrow,
    memory.read, memory.put, memory.add, memory.close, memory.free, memory.shardSum,
    memory.shardFill, memory.startRead, memory.stencil, memory.finishRead,
    memory.argument, memory.dispatch, memory.reclaim]
  let controls := [control.block, control.edge, control.finish, control.read, control.print,
    control.decide, control.receive, control.argument, control.alloc, control.store,
    control.load, control.free, control.readRange, control.rejected]
  let ops := operations ++ memoryOps.map (memoryBase + ·)
  controls.map (fun op => requirement (controlBase + op) scalar.i64) ++
    ops.flatMap fun op =>
      let types := if op == operation.fieldMul then [scalar.f32, scalar.f64]
        else if [memoryBase + memory.shardSum, memoryBase + memory.shardFill,
                 memoryBase + memory.put].contains op then [scalar.i64]
        else [scalar.i64, scalar.f32, scalar.f64]
      types.map (requirement op)

example : supported.Nodup := by decide +kernel

def define (name value : String) : String := s!"#define LLVOS_{name} {value}\n"

def header : String :=
  let tags := fun (group : String) (ids : List (String × Nat)) =>
    String.join (ids.map fun (k, v) => define (group ++ "_" ++ k) (toString v))
  "// Generated from LLVOS/ABI.lean\n#pragma once\n" ++
  define "GENERATION" (toString generation) ++ define "RUNTIME" (toString runtime) ++
  define "IMAGE" (toString image) ++ define "TRACE" (toString trace) ++
  define "RANK_ABI" (toString packed) ++ define "RANK_ABI_TEXT" (reprStr (toString packed)) ++
  define "ENTRY" entry ++ define "ENTRY_NAME" (reprStr entry) ++
  define "IMAGE_PREFIX" (reprStr imagePrefix) ++
  define "TRACE_HEADER" (reprStr s!"G{generation} T{trace} R{runtime} I{image}") ++
  define "EMBED_IMAGE" (embedded "image") ++ define "EMBED_SHARED" (embedded "shared") ++
  define "EMBED_POLICY" (embedded "jit_o2") ++
  tags "OP" operation.ids ++ define "MEM_BASE" (toString memoryBase) ++
  define "CONTROL_BASE" (toString controlBase) ++ define "MAXIMUM_BASE" (toString maximumBase) ++
  tags "CONTROL" control.ids ++ tags "ACCESS" access.ids ++ tags "ROUTE" route.ids ++
  tags "MEM" memory.ids ++ tags "TYPE" scalar.ids ++ tags "FIELD" field.ids ++
  "\n#include <stdint.h>\n" ++
  "static inline uint64_t llvos_supports(uint64_t abi, const uint64_t *ids, uint64_t count) {\n" ++
  "    if (abi != LLVOS_RANK_ABI || (count && !ids)) return 0;\n" ++
  "    for (uint64_t i = 0; i < count; ++i) switch (ids[i]) {\n" ++
  String.join (supported.map fun id => s!"    case {id}:\n") ++
  "        break;\n    default: return 0;\n    }\n    return 1;\n}\n"

end LLVOS.ABI

def LLVOS.adapterVersion : Nat := LLVOS.ABI.packed
