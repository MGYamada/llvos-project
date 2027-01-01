-- Experimental syntax only. The worker implementation is linked separately.
inductive Arg where
  | rank | size

inductive Op where
  | spawn (site : Nat) (arg : Arg) (target : Option Nat)
  | wait (site : Nat)

structure LLVM.Module where
  ir : String

def parse (source : String) : Except String (List Op) := do
  let lines := (source.splitOn "\n").map (·.trimAscii.toString) |>.filter (· != "")
  let "llo 1" :: lines := lines | throw "expected llo 1"
  unless lines.head? == some "define llo @boot() {" &&
      lines.reverse.take 2 == ["}", "ret void"] do
    throw "expected define llo @boot() { ... ret void }"
  let mut names : List String := []
  let mut live : List (String × Nat) := []
  let mut ops := #[]
  for line in (lines.drop 1).take (lines.length - 3) do
    match (line.replace "(" " " |>.replace ")" "").splitOn " " with
    | [name, "=", "spawn", "@square", "i64", arg, "on", target] =>
      unless name.startsWith "%" && name.length > 1 && !names.contains name do
        throw s!"invalid or duplicate handle {name}"
      let value ← match arg with
        | "%rank" => pure Arg.rank
        | "%size" => pure Arg.size
        | _ => throw s!"unknown operand {arg}"
      let place ← match target with
        | "all" => pure none
        | _ => match target.toNat? with
          | some i => pure (some i)
          | none => throw s!"invalid rank {target}"
      let site := names.length
      names := name :: names
      live := (name, site) :: live
      ops := ops.push (Op.spawn site value place)
    | ["wait", name] =>
      let some site := live.lookup name | throw s!"no live group {name}"
      live := live.filter (·.1 != name)
      ops := ops.push (Op.wait site)
    | _ => throw s!"unsupported instruction {line}"
  unless live.isEmpty do throw "unjoined group"
  return ops.toList

/-- Specialize placement, but keep every collective wait on every rank. -/
def lower (ops : List Op) (n : Nat) (rank : Fin n) : LLVM.Module := Id.run do
  let mut ir := "declare i64 @square(i64)\n\n" ++
    s!"define void @boot_{n}_{rank.val}(ptr %spawn, ptr %wait) " ++ "{\n"
  for op in ops do
    match op with
    | .spawn site arg target =>
      if target.isNone || target == some rank.val then
        let x := match arg with | .rank => rank.val | .size => n
        ir := ir ++ s!"  call void %spawn(i64 {site}, ptr @square, i64 {x})\n"
    | .wait site =>
      ir := ir ++ s!"  call void %wait(i64 {site})\n"
  return ⟨ir ++ "  ret void\n}\n"⟩

def specialize (ops : List Op) (n : Nat) : Except String (Fin n → LLVM.Module) := do
  if n == 0 then throw "expected at least one rank"
  for op in ops do
    if let .spawn _ _ (some i) := op then
      if i >= n then throw s!"rank {i} outside Fin {n}"
  return lower ops n

def main (args : List String) : IO Unit := do
  let [file, count, dir] := args | throw (IO.userError "usage: Emit.lean FILE.llo N DIR")
  let some n := count.toNat? | throw (IO.userError "invalid rank count")
  let family ← IO.ofExcept (parse (← IO.FS.readFile file) >>= fun ops => specialize ops n)
  IO.FS.createDirAll dir
  for i in List.finRange n do
    IO.FS.writeFile s!"{dir}/rank-{i.val}.ll" (family i).ir
