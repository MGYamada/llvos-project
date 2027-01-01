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

def header : String :=
  "// Generated from LLVOS/ABI.lean\n#pragma once\n" ++
  s!"#define LLVOS_GENERATION {generation}\n#define LLVOS_RUNTIME {runtime}\n" ++
  s!"#define LLVOS_IMAGE {image}\n#define LLVOS_TRACE {trace}\n" ++
  s!"#define LLVOS_ENTRY_NAME {reprStr entry}\n"

end LLVOS.ABI
