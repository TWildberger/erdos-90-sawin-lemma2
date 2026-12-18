module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Byte-Prefix Audit (`Audit.lean`)

Verifies at elaboration time that:
1. `Erdos90.sawin_lattice_reduction` depends solely on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (with zero `sorryAx` and zero `Lean.ofReduceBool` /
   `native_decide` compiler-trust axioms).
2. `Challenge.lean` and `Solution.lean` share identical declaration signatures for
   `ℝ²`, `unitDistNum`, and `Erdos90.sawin_lattice_reduction` via a compile-time
   `startsWith` template prefix check.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let axioms ← collectAxioms ``Erdos90.sawin_lattice_reduction
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in axioms do
    if ax ∉ allowed then
      throwError m!"Disallowed axiom in Erdos90.sawin_lattice_reduction: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startTag := "scoped[EuclideanGeometry] notation \"ℝ²\" => EuclideanSpace ℝ (Fin 2)"
  let marker := "        2 * (unitDistNum U : ℝ) := by"
  let chalTail := (chalSrc.splitOn startTag).drop 1
  let solTail := (solSrc.splitOn startTag).drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn marker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ marker)) then
        throwError "Solution.lean declaration block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Marker missing in Challenge.lean"
  | _, _ => throwError "Expected single declaration block in Challenge.lean and Solution.lean"

#print unitDistNum
#check Erdos90.sawin_lattice_reduction
#print axioms Erdos90.sawin_lattice_reduction
