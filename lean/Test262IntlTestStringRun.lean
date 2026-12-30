import Test262IntlTestStringRead
import Test262IntlTestStringChanges

/-!
Keep the entire helper trace. In particular a noReturn case still checks
the generated object and all invalid constructor inputs. It alone skips
the missing-value trial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTestString
open Values Objects


open Intl.TestString
open Intl.Options (ascii)

def count (k : Site) := k.values.length + (if k.noReturn then 5 else 6)
def run (k : Site) := (tasks k (upper k)).all (checks k)

structure Ran (k : Site) : Prop where
  changed : Changes k
  callback : Intl.TestString.Calls k
  missed : k.extra = true → ascii k.first ≠ ascii "any" ∧ ascii k.first ≠ ascii "currency"
  ordered : Series k (tasks k (upper k))
  total : (tasks k (upper k)).length = count k
  negative : (rejected (upper k)).length = 4
  fallbackCount : (fallback k).length = if k.noReturn then 0 else 1

theorem ran {k : Site} (ok : run k = true) : Ran k := by
  refine ⟨changes k,calls k,methodMiss k,series ok,?_,rfl,?_⟩
  · cases k with
    | currencyDisplay v => cases v <;> rfl
    | _ => rfl
  · unfold fallback
    cases k.noReturn <;> rfl

def verify (p : Program) := decide (p ≠ []) && p.all run

structure Passed (p : Program) : Prop where
  negative : NumberText.render (.ofInt (-1)) = some (ascii "-1")
  notEmpty : p ≠ []
  each : ∀ k ∈ p, Ran k

theorem verified {p} (yes : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at yes
  exact ⟨minusOne.1,yes.1,fun k mem => ran (yes.2 k mem)⟩

end JsProof.Test262.IntlTestString
