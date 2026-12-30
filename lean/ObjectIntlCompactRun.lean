import ObjectIntlCompactInput
import ObjectIntlCompactProfile

/-!
Admit only the small, plural-stable segment of the locale tables.
Checking that the original and final scales agree excludes any carry
into a power omitted from this finite model. Preserve sign and bypass
compact notation for non-finite values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Compact
open Sign (Site Parts profile)
open Exponent (magnitude calculate Scaled Decade)
open SignParts (rows)

def body (r : Exponent.Result) := r.raw.layout 1 false

def limits (loc : Site) (w : Width) (m : Int) (r : Exponent.Result) :=
  decide (-3 ≤ m ∧ m ≤ 8) && decide (r.power = power loc w m) &&
  (body r).wellFormed && decide ((body r).whole.length ≤ 5) &&
  decide ((rows (layout loc w r)).length ≤ 8) &&
  (!(loc = .de && w = .long && r.power = 6) ||
    decide (2 ≤ Round.fromUnits (body r).whole))

def finite (loc : Site) (w : Width) (n : Sample) : Option Parts := do
  let m ← magnitude n.decimal.coefficient n.decimal.places
  let r ← calculate (power loc w) slots n.decimal
  guard (limits loc w m r)
  return layout loc w r

structure Valid (loc : Site) (w : Width) (n : Sample) (out : Parts) : Prop where
  result : ∃ m r, Decade n.decimal.coefficient n.decimal.places m ∧ -3 ≤ m ∧ m ≤ 8 ∧
    Scaled (power loc w) slots n.decimal r ∧ r.power = power loc w m ∧
    (body r).WellFormed ∧ (body r).whole.length ≤ 5 ∧
    (GroupDigits.groups .min2 3 (body r).whole).flatten = (body r).whole ∧
    (loc = .de → w = .long → r.power = 6 → 2 ≤ Round.fromUnits (body r).whole) ∧
    out = layout loc w r
  bound : (rows out).length ≤ 8

theorem valid {loc w n out} (ok : finite loc w n = some out) : Valid loc w n out := by
  obtain ⟨m,observed,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨r,computed,finish⟩ := Assign.bind_some_iff.mp more
  obtain ⟨u,bound,last⟩ := Assign.bind_some_iff.mp finish
  have checks : limits loc w m r = true := by
    unfold guard at bound
    split at bound
    next h => exact h
    next => cases bound
  cases last
  rw [limits,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at checks
  obtain ⟨⟨⟨⟨⟨⟨lower,upper⟩,matchesPower⟩,formed⟩,short⟩,small⟩,plural⟩ := checks
  refine ⟨⟨m,r,Exponent.interval observed,lower,upper,Exponent.calculated computed,matchesPower,
    Round.Body.sound formed,short,GroupDigits.digitOrder (by decide) _ _,?_,rfl⟩,small⟩
  intro de long six
  rw [de,long,six] at plural
  exact of_decide_eq_true plural

def render (loc : Site) (w : Width) : Input → Option Parts
  | .finite n => finite loc w n
  | .nan => some (Sign.partition (profile loc) .plain .auto .nan)
  | .infinity b => some (Sign.partition (profile loc) .plain .auto (.infinity b))

inductive Rendered (loc : Site) (w : Width) : Input → Parts → Prop where
  | finite : Valid loc w n out → Rendered loc w (.finite n) out
  | nan : Rendered loc w .nan (Sign.partition (profile loc) .plain .auto .nan)
  | infinity : Rendered loc w (.infinity b) (Sign.partition (profile loc) .plain .auto (.infinity b))

theorem rendered {loc w x out} (ok : render loc w x = some out) : Rendered loc w x out := by
  cases x with
  | nan => cases ok; exact .nan
  | infinity b => cases ok;exact .infinity
  | finite n => exact .finite (valid ok)

theorem Rendered.bounded {loc w x out} (ok : Rendered loc w x out) :
    (rows out).length ≤ Arrays.maxLength := by
  cases ok with
  | nan => exact SignParts.bounded _ _ _ _
  | infinity => exact SignParts.bounded _ _ _ _
  | finite result => exact Nat.le_trans result.bound (by decide)

end JsProof.Objects.Intl.Compact
