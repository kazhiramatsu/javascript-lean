import JSourceCallReaderCompare

/-! Apply a comparison inside a larger accepted source string. The two
surrounding normalized trees must have the same hole and siblings.
The enclosing source can cross the byte bound, so both parses are
checked explicitly. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}
variable {cfg : Input} {st post other : St} {cx : Ctx} {n i : Nat}
  {e f : E .t_expr} {x y : Flow.Val} {out : Out}

def Filled (whole piece : String) (place : CallTree.Place) :=
  ∃ a b, read whole = some a ∧ read piece = some b ∧
    CallTree.raw a = CallTree.plug (CallTree.raw b) place

theorem compare_raw (a : read left = some q) (b : read right = some r) :
    compare left right = CallTree.compare (CallTree.raw q) (CallTree.raw r) := by
  have eq := normalized_compare a b
  rw [(read_iff.mp a).canonical,(read_iff.mp b).canonical] at eq
  exact eq

theorem replace {whole other : String} {place : CallTree.Place}
    (same : compare left right = some .equivalent)
    (one : Filled whole left place) (two : Filled other right place) :
    compare whole other = some .equivalent := by
  obtain ⟨a,b,outerA,innerA,sourceA⟩ := one
  obtain ⟨c,d,outerB,innerB,sourceB⟩ := two
  rw [compare_raw innerA innerB] at same
  rw [compare_raw outerA outerB,sourceA,sourceB]
  apply CallTree.congruence same
  rw [← sourceA,← CallTree.none_iff,CallTree.complete.1 _ (read_iff.mp outerA).valid]
  exact fun eq => nomatch eq

theorem different_iff (cfg : Input) :
    (∃ x, compare left right = some (.different x)) ↔
      ∃ x, Separates cfg left right x := by
  constructor
  · rintro ⟨x,choice⟩
    exact ⟨_,counterexample cfg choice⟩
  · rintro ⟨x,separates⟩
    have clash := separates.refutes
    obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,⟨_,l,_⟩,_⟩,⟨_,⟨_,r,_⟩,_⟩⟩ := separates
    cases check : compare left right with
    | none =>
      rcases compare_none.mp check with bad | bad
      · rw [compile,bad] at l; cases l
      · rw [compile,bad] at r; cases r
    | some verdict =>
      cases verdict with
      | equivalent => exact False.elim (clash ((same_iff cfg).mp check))
      | different input => exact ⟨input,rfl⟩

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.compare_raw
#print axioms JsProof.JSCert.Source.CallReader.replace
#print axioms JsProof.JSCert.Source.CallReader.different_iff
