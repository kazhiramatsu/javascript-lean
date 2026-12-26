import ValueDomain

/-!
The synchronous Test262 assertion contract on primitive values. The harness
implements SameValue with strict equality, a reciprocal test at zero and
two self-comparisons. The proofs below justify the shortcut to equality
for the canonical Number representation used by the model.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Harness
open Values

def strict (a b : Datum) : Bool :=
  match a, b with
  | .number x, .number y => x.strictEqual y
  | _, _ => decide (a = b)

-- Used only on the path where each operand is a zero Number.
def reciprocalOfZero : Datum → Datum
  | .number (.signed true _) => .number Number.negInfinity
  | _ => .number Number.posInfinity

def same (a b : Datum) : Bool :=
  if strict a b then
    !strict a (.number Number.posZero) || strict (reciprocalOfZero a) (reciprocalOfZero b)
  else
    !strict a a && !strict b b

theorem self (a : Datum) : strict a a = true ↔ a ≠ .number .nan := by
  cases a <;> simp [strict, Number.strictEqual_self]

theorem different (a b : Datum) (h : strict a b = true) :
    a = b ∨ (a = .number Number.posZero ∧ b = .number Number.negZero) ∨
    (a = .number Number.negZero ∧ b = .number Number.posZero) := by
  cases a <;> cases b <;> simp [strict, Number.strictEqual_iff] at h ⊢
  all_goals first | exact h | exact h.2.2

theorem same_iff (a b : Datum) : same a b = true ↔ a = b := by
  unfold same
  cases h : strict a b with
  | true =>
    rcases different a b h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have real : reciprocalOfZero a ≠ .number .nan := by
        unfold reciprocalOfZero
        split <;> intro e <;> cases e
      simp [(self _).mpr real]
    · decide
    · decide
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true']
    have bad (x : Datum) (hx : strict x x = false) : x = .number .nan := by
      by_cases hn : x = .number .nan
      · exact hn
      · cases hx.symm.trans ((self x).mpr hn)
    constructor
    · exact fun ⟨x,y⟩ => (bad a x).trans (bad b y).symm
    · rintro rfl
      exact ⟨h,h⟩

-- A test assertion can complete normally only on these paths. The message
-- argument, when present, is always a successfully evaluated string literal.
inductive Returns : Option Bool → Datum → Datum → Prop
  | assertTrue : Returns none (.flag true) .undef
  | sameValue {x y} : same x y = true → Returns (some true) x y
  | notSameValue {x y} : same x y = false → Returns (some false) x y

def accepts (kind : Option Bool) (x y : Datum) : Bool :=
  match kind with
  | none => decide (x = .flag true ∧ y = .undef)
  | some b => decide (decide (x = y) = b)

theorem accepts_iff (kind : Option Bool) (x y : Datum) :
    accepts kind x y = true ↔ Returns kind x y := by
  have eq : same x y = decide (x = y) := Bool.eq_iff_iff.mpr
    ((same_iff _ _).trans decide_eq_true_iff.symm)
  cases kind with
  | none =>
    rw [accepts, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with ⟨rfl,rfl⟩; exact .assertTrue, fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | some b =>
    rw [accepts, decide_eq_true_eq, ← eq]
    cases b
    · exact ⟨.notSameValue, fun h => by cases h; assumption⟩
    · exact ⟨.sameValue, fun h => by cases h; assumption⟩

end JsProof.Test262.Harness
