import ObjectIntlExponentGrid

/-!
ComputeExponent for nonnegative magnitudes after stripping the sign.
Use the initial exponent if rounding either gives zero or preserves the
decade. Otherwise recompute using m+1. The final digit choice is always
performed on the original value scaled with the selected exponent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Exponent
open Round (Decimal Raw Rounded)

inductive Choice (scale : Int → Int) (m : Int) (r : Raw) : Int → Prop where
  | empty : r.digits = 0 → Choice scale m r (scale m)
  | exact {k} : r.digits ≠ 0 → RawMagnitude r k → k = m - scale m →
      Choice scale m r (scale m)
  | changed {k} : r.digits ≠ 0 → RawMagnitude r k → k ≠ m - scale m →
      Choice scale m r (scale (m+1))

def choose (scale : Int → Int) (m : Int) (r : Raw) : Option Int := do
  if r.digits = 0 then return scale m
  let k ← magnitude (r.digits * 10^r.down) r.up
  return if k = m - scale m then scale m else scale (m+1)

theorem chosen {scale m r e} (ok : choose scale m r = some e) : Choice scale m r e := by
  unfold choose at ok
  split at ok
  next zero => cases ok;exact .empty zero
  next nonzero =>
    obtain ⟨k,hit,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    split
    next same => exact .exact nonzero (interval hit) same
    next diff => exact .changed nonzero (interval hit) diff

def exponent (scale : Int → Int) (slots : Digits.Parts) (x : Decimal) : Option Int := do
  if x.coefficient = 0 then return 0
  let m ← magnitude x.coefficient x.places
  let r ← Round.run .halfExpand (move x (scale m)) slots
  choose scale m r

inductive Computed (scale : Int → Int) (slots : Digits.Parts) (x : Decimal) : Int → Prop where
  | zero : x.coefficient = 0 → Computed scale slots x 0
  | check {m y r e} : x.coefficient ≠ 0 → Decade x.coefficient x.places m →
      Shifted x (scale m) y → Rounded .halfExpand y slots r →
      Choice scale m r e → Computed scale slots x e

theorem computed {scale slots x e} (ok : exponent scale slots x = some e) :
    Computed scale slots x e := by
  unfold exponent at ok
  split at ok
  next zero => cases ok;exact .zero zero
  next nonzero =>
    obtain ⟨m,source,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨r,done,after⟩ := Assign.bind_some_iff.mp more
    exact .check nonzero (interval source) (moved ..) (Round.rounded done) (chosen after)

structure Result where
  power : Int
  raw : Raw
  deriving Repr, Lean.ToExpr, DecidableEq

def calculate (scale : Int → Int) (slots : Digits.Parts) (x : Decimal) : Option Result := do
  let e ← exponent scale slots x
  let r ← Round.run .halfExpand (move x e) slots
  return ⟨e,r⟩

structure Scaled (scale : Int → Int) (slots : Digits.Parts) (x : Decimal) (out : Result) : Prop where
  power : Computed scale slots x out.power
  final : ∃ y, Shifted x out.power y ∧ Rounded .halfExpand y slots out.raw

theorem calculated {scale slots x out} (ok : calculate scale slots x = some out) :
    Scaled scale slots x out := by
  obtain ⟨e,selected,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨r,settled,answer⟩ := Assign.bind_some_iff.mp more
  cases answer
  exact ⟨computed selected,_,moved ..,Round.rounded settled⟩

end JsProof.Objects.Intl.Exponent
