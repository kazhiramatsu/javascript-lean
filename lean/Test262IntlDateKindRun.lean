import Test262IntlDateKindRead
import Test262IntlDateKindGrid
import Test262IntlDateKindCount

/-!
Bind validated constructor results to the exact schedule for the selected receiver method. The named-zone matrix requires the zone to be available. The UTC-only counter examples have no such precondition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateKind
open Values Objects


def verify := accepts

def Consequences (p : Program) : Prop :=
  match p.choice with
  | .grid n => Grid.Covered p.parts n
  | .count =>
    Arrays.literal none (Counter.objects.map (fun f => some (Intl.DateKind.receiver f))) =
        some Counter.source ∧ Counter.Series p.parts 0 0 Counter.objects

structure Passed (p : Program) : Prop where
  construction : Prepared p
  run : ∀ zoneAvailable, Available p zoneAvailable → Consequences p

theorem verified {p} (ok : verify p = true) : Passed p := by
  refine ⟨prepared ok,?_⟩
  intro _ _
  rw [Consequences]
  cases p.choice with
  | grid n => exact Grid.covered ..
  | count => exact ⟨Counter.materialized,Counter.complete _⟩

end JsProof.Test262.IntlDateKind
