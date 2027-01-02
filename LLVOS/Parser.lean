module

public import LLVOS.FloatLiteral

public section

namespace LLVOS.Parser

structure Line where
  number : Nat
  words : List String
  deriving Repr

def tokenize (source : String) : List Line := Id.run do
  let mut lines := #[]
  for (line, number) in (source.splitOn "\n").zipIdx 1 do
    let mut body := (line.splitOn ";").headD ""
    for c in ["(", ")", ",", "=", "{", "}"] do
      body := body.replace c (" " ++ c ++ " ")
    let words := (body.splitToList Char.isWhitespace).filter (· != "")
    unless words.isEmpty do lines := lines.push (Line.mk number words)
  return lines.toList

def name (sigil : Char) (s : String) : Except Diagnostic Unit := do
  let c :: x :: xs := s.toList | throw <| diagnostic .invalidIdentifier s!"invalid identifier '{s}'" [s]
  unless c == sigil && (x.isAlpha || x == '_') &&
      xs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.') do
    throw <| diagnostic .invalidIdentifier s!"invalid identifier '{s}'" [s]

def number (s : String) (limit : Nat) : Except Diagnostic Nat := do
  let some x := decimalNat? s | throw <| diagnostic .invalidNumber s!"expected an unsigned integer, got '{s}'"
  if x > limit then throw <| diagnostic .invalidNumber s!"integer '{s}' exceeds {limit}"
  return x

def fpOp? : String → Option FPOp
  | "fadd" => some .add
  | "fsub" => some .sub
  | "fmul" => some .mul
  | "fdiv" => some .div
  | _ => none

end LLVOS.Parser
