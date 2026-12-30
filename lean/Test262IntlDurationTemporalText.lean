import Test262IntlDurationTemporalOutput
import ObjectIntlDurationCharacterLoop

/-!
A source helper may compare the UTF-16 characters of two strings as if they were part records. Keep the stronger formatter equality separate from the actual assertion schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTemporal
open Values Objects


open Intl.Duration Intl.Duration.Render

def callsParts (p : Program) : Bool :=
  match p.command with
  | .compare .. => false
  | .rewrite _ => p.parts

structure Comparison (helper : Bool) (a b : Record) : Prop where
  stronger : SameOutput false a b
  observed : helper = true → ∀ e sep s,
    (render (reports e sep s a)).length ≤ Arrays.maxLength →
    Characters.Compared (render (reports e sep s a)) (render (reports e sep s b))

theorem comparison (helper : Bool) {a b} (eq : a = b) : Comparison helper a b := by
  cases eq
  exact ⟨identical false rfl,fun _ _ _ _ h => (Characters.compared_iff h).mpr rfl⟩

end JsProof.Test262.IntlDurationTemporal
