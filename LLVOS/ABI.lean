module

@[expose] public section

namespace LLVOS.ABI

-- The generation tracks language changes. These three boundaries advance
-- independently, only when their corresponding contract becomes incompatible.
def generation : Nat := 1
def runtime : Nat := 1
def image : Nat := 1
def trace : Nat := 1

def entry := s!"llvos_entry_v{generation}_{runtime}"
def runImage := s!"llvos_run_image_v{generation}_{runtime}"
def imageMain := s!"llvos_image_main_v{generation}_{runtime}"
def imageSymbol := s!"llvos_embedded_v{generation}_{image}"
def imageFormat := "llvos.image"
def traceFormat := "llvos.trace"
def defaultLimit : Nat := 1000000

-- Tags 1..64 describe the exact integer width, including scalar-only widths.
def floatTag : Nat := 65
def doubleTag : Nat := 66

inductive Access where
  | scalar | read | mut | add | mul | smax | smin | umax | umin | max | min
  deriving DecidableEq, Repr, Inhabited

def Access.names := #["scalar", "read", "mut", "add", "mul", "smax", "smin", "umax", "umin", "max", "min"]
def Access.all : Array Access := #[.scalar, .read, .mut, .add, .mul, .smax, .smin, .umax, .umin, .max, .min]
def Access.code (a : Access) : Nat := Access.all.idxOf a
def Access.name (a : Access) : String := Access.names[a.code]!
def Access.output (a : Access) : Bool := a != .scalar && a != .read
def Access.reducing (a : Access) : Bool := a.output && a != .mut

/-- Per-formal launch hints. Nonzero always permits a whole snapshot.
    With the index hint the entry also provides an initially zero
    view offset in args[argc + i], in elements relative to the slice. -/
inductive Read where
  | unused | snapshot | index
  deriving DecidableEq, Repr, Inhabited

def Read.code : Read → Nat
  | .unused => 0
  | .snapshot => 1
  | .index => 2

inductive Fault where
  | bounds | division | shift | limit | intrinsic
  deriving DecidableEq, Repr, Inhabited

def Fault.all : Array Fault := #[.bounds, .division, .shift, .limit, .intrinsic]
def Fault.names := #["bounds", "division", "shift", "limit", "intrinsic"]
def Fault.messages := #["load out of bounds", "invalid integer division", "invalid shift count",
  "kernel execution limit exceeded", "invalid intrinsic operand"]
def Fault.code (f : Fault) : Nat := Fault.all.idxOf f + 1
def Fault.message (f : Fault) : String := Fault.messages[f.code - 1]!

/-- Slot order for the native callback table passed to the specialized entry. -/
def callbacks := #["alloc", "external", "split", "merge", "launch", "wait", "load", "release", "status", "visit"]

def header : String := Id.run do
  let mut h := "// Generated from LLVOS/ABI.lean\n#pragma once\n" ++
    s!"#define LLVOS_GENERATION {generation}\n#define LLVOS_RUNTIME {runtime}\n" ++
    s!"#define LLVOS_IMAGE {image}\n#define LLVOS_TRACE {trace}\n" ++
    s!"#define LLVOS_ENTRY_SYMBOL {entry}\n#define llvos_run_image {runImage}\n" ++
    s!"#define LLVOS_IMAGE_MAIN {imageMain}\n#define LLVOS_EMBEDDED_IMAGE {imageSymbol}\n" ++
    s!"#define LLVOS_IMAGE_FORMAT {reprStr imageFormat}\n#define LLVOS_TRACE_FORMAT {reprStr traceFormat}\n" ++
    s!"#define LLVOS_ENTRY_NAME {reprStr entry}\n#define LLVOS_DEFAULT_LIMIT {defaultLimit}\n" ++
    s!"#define LLVOS_FLOAT {floatTag}\n#define LLVOS_DOUBLE {doubleTag}\n" ++
    s!"#define LLVOS_READ_UNUSED {Read.unused.code}\n#define LLVOS_READ_SNAPSHOT {Read.snapshot.code}\n" ++
    s!"#define LLVOS_READ_INDEX {Read.index.code}\n"
  h := h ++ s!"#define LLVOS_CALLBACK_COUNT {callbacks.size}\n"
  for name in callbacks, i in [:callbacks.size] do
    h := h ++ s!"#define LLVOS_OP_{name.toUpper} {i}\n"
  for a in Access.all do
    h := h ++ s!"#define LLVOS_ACCESS_{a.name.toUpper} {a.code}\n"
  for f in Fault.all do
    h := h ++ s!"#define LLVOS_FAULT_{Fault.names[f.code - 1]!.toUpper} {f.code}\n"
  h := h ++ "static inline const char *llvos_fault_message(unsigned code) {\n  switch (code) {\n"
  for f in Fault.all do
    h := h ++ s!"    case {f.code}: return {reprStr f.message};\n"
  return h ++ "    default: return \"unknown execution failure\";\n  }\n}\n"

end LLVOS.ABI
