import JPreservationCertified

/-!
Raw equality of the whole typed command and its produced tree determines
the judgment. This makes it possible to combine introduction and inversion
theorems even when two derivations chose different typing witnesses.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

private def resultSort : Ty → Ty
  | .request r => .reply r
  | _ => .t_out

private def Fields : Command → T → Prop
  | .launch p, o => Has .t_prog p ∧ Has .t_out o
  | .run s c a e, o =>
    Has .t_state s ∧ Has .t_execution_ctx c ∧ Has a e ∧ Has (resultSort a) o

private def contextual (s : E .t_state) (c : E .t_execution_ctx) :
    (a : Ty) → E a → E (resultSort a) → Option Judgment
  | .t_ext_expr, e, o => some (.expr s c e o)
  | .t_ext_stat, e, o => some (.stat s c e o)
  | .t_ext_prog, e, o => some (.prog s c e o)
  | .request _, e, o => some (.spec s c e o)
  | _, _, _ => none

private def assemble : (cmd : Command) → (o : T) → Fields cmd o → Option Judgment
  | .launch p, o, h => some (.javascript ⟨p,h.1⟩ ⟨o,h.2⟩)
  | .run s c a e, o, h =>
    contextual ⟨s,h.1⟩ ⟨c,h.2.1⟩ a ⟨e,h.2.2.1⟩ ⟨o,h.2.2.2⟩

private theorem assembled (j : Judgment) :
    ∃ f, assemble (command j) (produced j) f = some j := by
  cases j with
  | javascript p o => exact ⟨⟨p.property,o.property⟩,rfl⟩
  | prog s c e o | expr s c e o | stat s c e o | spec s c e o =>
    exact ⟨⟨s.property,c.property,e.property,o.property⟩,rfl⟩

theorem judgment_ext {j j' : Judgment} (same : command j = command j')
    (out : produced j = produced j') : j = j' := by
  have form := assembled j
  rw [same,out] at form
  obtain ⟨_,left⟩ := form
  obtain ⟨_,right⟩ := assembled j'
  exact Option.some.inj (left.symm.trans right)

end JsProof.JSCert.Typed.Invariant.Window
