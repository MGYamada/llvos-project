import FinSystem
import CoTangent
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
  IO.println "FinSystem and placement passed"

private def testCoTangent : IO Unit := do
  let readMode : CoTangent.Borrow Nat := .read
  let writeMode : CoTangent.Borrow Nat := .write
  let first : CoTangent.Borrow Nat := .accumulate 0
  let other : CoTangent.Borrow Nat := .accumulate 1
  ensure (readMode.compatible readMode && first.compatible first) "shared modes"
  ensure (!(first.compatible other || first.compatible readMode || first.compatible writeMode ||
    writeMode.compatible writeMode)) "no mixed-mode loans or incompatible epochs"
  ensure (CoTangent.pullbackCopy ([1,2,2,3] : List UInt64) == 8) "multiplicity"
  ensure (CoTangent.pullbackCopy ([] : List UInt64) == 0) "no writers"

  IO.println "CoTangent borrows and pullback passed"

private def testSSA : IO Unit := do
  let idx ← IO.ofExcept (SSA.index #[.jump 1, .branch (.lit 1) 1 1])
  ensure (SSA.matchesPreds idx 1 [0, 1, 1]) "preserve duplicate edges"
  rejects (SSA.index #[.jump 0]) "illegal branch to entry"
  rejects (SSA.index #[.ret, .ret]) "unreachable basic block"
  let swap : Array SSA.Phi :=
    #[⟨0, .int 64, #[(1, .reg 1)]⟩, ⟨1, .int 64, #[(1, .reg 0)]⟩]
  ensure ((← IO.ofExcept (SSA.enter swap 1 #[12, 23])) == #[23, 12]) "parallel phi swap"
  IO.println "SSA control flow and simultaneous phi passed"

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
  rejects (LLO1.Ref.run p (← IO.ofExcept (p.inputs 1 [])) 1 0)
    "reference entry @run exhausted its limit of 0 basic block entries (reference only)"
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

private def testIntrinsics : IO Unit := do
  let source := "llo 1
define llo @run(i64 %n, double %x) system %size {
  %pair = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %n, i64 1)
  %length = extractvalue { i64, i1 } %pair, 0
  %overflow = extractvalue { i64, i1 } %pair, 1
  %a = alloc double %length
  %s = call double @llvm.sin.f64(double %x)
  %c = call double @llvm.cos.f64(double %x)
  %count = call i64 @llvm.ctpop.i64(i64 %n)
  release %a
  ret double %s, double %c, i64 %count, i1 %overflow
}"
  let admit := fun text => (LLO1.parse text >>= LLO1.check).mapError toString
  let p ← IO.ofExcept (admit source)
  let result ← IO.ofExcept (LLO1.runReference p 2 ["n=7", "x=-0.0"])
  ensure (result.results == #[0x8000000000000000, 0x3ff0000000000000, 3, 0])
    "reference intrinsics, signed zero and pair projections"
  rejects (admit (source.replace "@llvm.sin.f64" "@llvm.sin.f32")) "wrong signature"
  rejects (admit (source.replace "@llvm.ctpop.i64" "@llvm.unknown.i64")) "unsupported intrinsic"
  let names := LLO1.Intrinsic.catalog.map Prod.fst
  ensure (names.eraseDups.length == names.length) "unique intrinsic names"
  IO.println "LLVM intrinsic validation and reference execution passed"

def main : IO Unit := do
  testSystems
  testCoTangent
  testSSA
  testLLO1
  testIntrinsics
