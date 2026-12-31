import Test262IntlPrecisionPartsRead
import Test262IntlPrecisionPartsCompare
import ObjectIntlPrecisionPartsLayout
import Test262IntlPlainNumberInput

/-!
Number literal → shortest decimal → scaled or unscaled magnitude →
rounding grid → grouped integer parts → complete harness comparison.
Each group is checked against its own constructor and receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPrecisionParts
open Values Objects


open Intl.PrecisionParts (Plan Formatted partition formatted)

def trial (p : Plan) (t : Trial) :=
  decide (t.expected.length ≤ 8) && match IntlPlainNumber.literal t.argument with
  | none => false
  | some x => decide (partition p x = some t.expected)

def observed (deep : Bool) (p : Plan) (t : Trial) :=
  (∃ x, IntlPlainNumber.FromLiteral t.argument x ∧ Formatted p x t.expected) ∧
    Matched deep t.expected

theorem successful {p t} (ok : trial p t = true) (deep : Bool) :
    observed deep p t := by
  rw [trial,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨?_,matched deep ok.1⟩
  have outcome := ok.2
  cases found : IntlPlainNumber.literal t.argument with
  | none => rw [found] at outcome;cases outcome
  | some x =>
    rw [found] at outcome
    exact ⟨_,IntlPlainNumber.converted found,formatted (of_decide_eq_true outcome)⟩

def all (g : Group) := g.2.all (trial g.1)
def counts (g : Group) := (g.1,g.2.length)

def verify (deep : Bool) (p : Program) :=
  decide ((!deep) = p.helper ∧ p.groups.map counts = order p.helper) && p.groups.all all

structure Passed (deep : Bool) (p : Program) : Prop where
  branch : (!deep) = p.helper
  shape : p.groups.map counts = order p.helper
  runs : ∀ g ∈ p.groups, ∀ t ∈ g.2, observed deep g.1 t

theorem verified {deep p} (ok : verify deep p = true) : Passed deep p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro g mg t mt
  have checked : g.2.all (trial g.1) = true := (Values.checked_all _ _).mp ok.2 g mg
  exact successful ((Values.checked_all _ _).mp checked t mt) deep

end JsProof.Test262.IntlPrecisionParts
