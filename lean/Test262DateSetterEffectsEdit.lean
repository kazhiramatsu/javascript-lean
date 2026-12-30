import Test262DateSetterEffectsCalls

/-! Distinguish the early NaN return of an invalid receiver from
an actual write of NaN. Full-year setters use +0 as their seed when
the original date is invalid. Annex B setYear has its own dispatch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096

inductive Setter where
  | regular (utc : Bool) (f : Field)
  | legacy
  deriving Lean.ToExpr

def Setter.arity : Setter → Nat
  | .regular _ f => f.arity
  | .legacy => 1

def Setter.name : Setter → String
  | .regular utc f => (Method.set utc f).name
  | .legacy => AnnexDate.Entry.writeYear.name

def seed (bad : Bool) : Epoch := if bad then .invalid else .finite 0

theorem valid (bad : Bool) : (seed bad).Valid := by
  cases bad
  · exact (show -limit ≤ 0 ∧ 0 ≤ limit by decide)
  · exact trivial

def result (bad : Bool) (f : Field) : Edit :=
  if bad && decide (f ≠ .fullYear) then .leave else .store .invalid

theorem change_zero {xs : List Input} {f : Field} (nonempty : 0 < xs.length) (fits : xs.length ≤ Field.arity f) :
    change f 0 (invalids xs) = some (.store .invalid) := by
  have size := count xs
  have accepted : (!(invalids xs).isEmpty && decide ((invalids xs).length ≤ f.arity)) = true := by
    rw [size]
    cases xs with
    | nil => cases nonempty
    | cons a xs => exact Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true fits⟩
  cases xs with
  | nil => cases nonempty
  | cons a xs =>
    rw [change,accepted]
    rfl

theorem listed {utc f} (fits : 0 < Field.arity f) :
    (Method.set utc f).listed = true := by
  cases f <;> first | rfl | cases fits

theorem edit_invalid {xs : List Input} {f : Field} (bad utc : Bool)
    (nonempty : 0 < xs.length) (fits : xs.length ≤ f.arity) :
    edit (.set utc f) (seed bad) (invalids xs) = some (result bad f) := by
  have positive := Nat.lt_of_lt_of_le nonempty fits
  have zero := change_zero nonempty fits
  cases bad <;> cases f <;> first | exact zero | rfl | cases positive

theorem result_invalid (bad : Bool) (f : Field) :
    (result bad f).result = .invalid := by
  unfold result; split <;> rfl

theorem legacy_invalid (bad : Bool) : LegacyYear.setYear (seed bad) .invalid = some .invalid := by
  cases bad <;> rfl

end JsProof.Test262.DateSetterEffects
