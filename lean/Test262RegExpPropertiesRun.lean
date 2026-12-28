import Test262RegExpPropertiesSpecies

/-! An empty enumeration preserves the initialized local exactly.
The accessor branch keeps the receiver and getter identities separate.
Expected values are consumed only at the assertions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpProperties
open Objects
open StringMatchIterator (speciesGetter)
open Values (Number)

inductive Program where
  | own (expected : Bool)
  | loop (own enumerable : Bool) (initial expected : Nat)
  | getter (expectReceiver : Bool)
  deriving Repr, Lean.ToExpr

def expected (useReceiver : Bool) := if useReceiver then receiver.1 else speciesGetter

def check : Program → Bool
  | .own yes => yes
  | .loop yes visible n m => yes && !visible && decide (n = m)
  | .getter b => decide (receiver.1 = expected b)

inductive Verified : Program → Prop where
  | present : Present → Verified (.own true)
  | hidden : Hidden → Number.ofNat n = Number.ofNat m → Verified (.loop true false n m)
  | borrowed : Extracted → Objects.Value.object receiver.1 = .object (expected b) →
      Verified (.getter b)

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | own b =>
    change b = true at ok
    subst b
    exact .present present
  | loop yes visible n m =>
    obtain ⟨props,same⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rfl,hiddenFlag⟩ := Bool.and_eq_true_iff.mp props
    cases visible with
    | false => exact .hidden hidden (congrArg Number.ofNat (of_decide_eq_true same))
    | true => cases hiddenFlag
  | getter b => exact .borrowed extracted (congrArg Objects.Value.object (of_decide_eq_true ok))

end JsProof.Test262.RegExpProperties
