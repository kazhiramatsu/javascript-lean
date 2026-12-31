import ObjectIntlPrecisionPartsOptions

/-!
NumberFormat partitions under en-US data. An arbitrary exact carry can
remove a coefficient digit without changing the represented rational
value. Grouping follows the rounding step, including the carry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PrecisionParts
open Values (Text)
open Sign (Parts part)
open PlainNumber (english)
open Round (Grid Raw Decimal toPrecision)

theorem carry (g : Grid) (k drop : Nat) :
    let result := toPrecision g (k+1) drop (10^(k+1))
    result.digits = 10^k ∧
      result.digits * 10^result.down * 10^g.up = 10^(k+1) * 10^g.down * 10^result.up := by
  obtain ⟨up,d,s⟩ := g
  simp only [toPrecision,ite_true,Nat.pow_succ,Nat.mul_div_cancel _ (show 0 < 10 by decide)]
  refine ⟨True.intro,?_⟩
  cases up with
  | zero =>
    change 10^k * 10^(d+1) * 1 = 10^k * 10 * 10^d * 1
    rw [Nat.pow_succ,Nat.mul_comm (10^d) 10,Nat.mul_assoc (10^k) 10 (10^d)]
  | succ n =>
    change 10^k * 10^d * 10^(n+1) = 10^k * 10 * 10^d * 10^n
    rw [Nat.pow_succ,Nat.mul_comm (10^n) 10,Nat.mul_assoc (10^k) 10 (10^d),
      Nat.mul_comm 10 (10^d),Nat.mul_assoc (10^k) (10^d) (10 * 10^n),
      Nat.mul_assoc (10^k) (10^d * 10) (10^n),Nat.mul_assoc (10^d) 10 (10^n)]

def magnitude (p : Plan) (x : Decimal) : Decimal :=
  if p = .percent then PlainNumber.scale .percent x else x

def digits (p : Plan) (x : Decimal) (r : Raw) : Parts :=
  let numeral := if p = .percent then PlainNumber.Plan.percent else .usual
  PlainNumber.digits english numeral x r ++ if p = .unit then [part "unit" [37]] else []

def partition (p : Plan) (x : Decimal) : Option Parts := do
  let r ← Round.run .halfExpand (magnitude p x) p.slots
  guard (r.layout 1 false).wellFormed
  let ps := digits p x r
  guard (Strings.allowed (ps.flatMap Prod.snd))
  return ps

structure Formatted (p : Plan) (x : Decimal) (ps : Parts) : Prop where
  options : Setup p
  scaled : p = .percent → magnitude p x = ⟨x.negative,x.coefficient*100,x.places⟩
  unchanged : p ≠ .percent → magnitude p x = x
  result : ∃ r, Round.Rounded .halfExpand (magnitude p x) p.slots r ∧
    (r.layout 1 false).WellFormed ∧
    (GroupDigits.groups .auto 3 (r.layout 1 false).whole).flatten = (r.layout 1 false).whole ∧
    ps = digits p x r
  fits : Text.Representable (ps.flatMap Prod.snd)

theorem formatted {p x ps} (ok : partition p x = some ps) : Formatted p x ps := by
  obtain ⟨r,run,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,next⟩ := Assign.bind_some_iff.mp next
  obtain ⟨_,allowed,last⟩ := Assign.bind_some_iff.mp next
  cases last
  refine ⟨setup _,fun eq => by cases eq;rfl,fun ne => by rw [magnitude,ite_eq_right ne],
    ⟨r,Round.rounded run,Round.Body.sound ?_,GroupDigits.digitOrder (by decide) _ _,rfl⟩,
    Strings.allowed_iff.mp ?_⟩
  · unfold guard at valid
    split at valid
    · assumption
    · cases valid
  · unfold guard at allowed
    split at allowed
    · assumption
    · cases allowed

end JsProof.Objects.Intl.PrecisionParts
