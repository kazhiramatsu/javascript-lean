import FlowResizeAttemptVisit

/-! Keep the original layout and source fragments for both modes.
Only the semantics of the assembled request pair is restated. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedRABAttemptComposition
open TypedRABAttempt.Staged (read assemble)
open IteratorFragments (Spells)
open ResizeAttempts (TypedChecked typed_checked)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source l items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells (read l) true items source ∧
    assemble items = some p ∧ TypedChecked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABAttempt.Staged.Pass strict effective :=
  ⟨fun ⟨a,b,l,x,p,bind,header,spell,parse,ok⟩ =>
    ⟨a,b,l,x,p,bind,header,spell,parse,typed_checked.mp ok⟩,
    fun ⟨a,b,l,x,p,bind,header,spell,parse,ok⟩ =>
    ⟨a,b,l,x,p,bind,header,spell,parse,typed_checked.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABAttempt.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABAttempt.Staged.passBoth cert bind comment strict)

end JsProof.Test262.TypedRABAttemptComposition
