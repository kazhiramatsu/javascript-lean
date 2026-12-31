import ObjectIntlBigDecimalOptions

/-!
BigInt enters FormatNumeric at its exact magnitude. Multiply by 100
before rounding percent and group after rounding. Only the final
layout depends on the selected CLDR profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.BigDecimal
open Values (Text)
open Sign (Parts part literal)

structure Data where
  group : Text
  point : Text
  percentGap : Text
  deriving Repr, DecidableEq

def Site.data (site : Site) : Data :=
  ⟨site.region.separator,(Sign.profile site.keys).dot,if site = .germany then [160] else []⟩

def amount (p : Plan) (z : Int) : Round.Decimal :=
  ⟨decide (z < 0),z.natAbs * (if p.percent then 100 else 1),0⟩

def suffix (d : Data) (p : Plan) : Parts :=
  if p.percent then (if d.percentGap.isEmpty then [] else [part "literal" d.percentGap])
    ++ [part "percentSign" [37]] else []

def parts (d : Data) (p : Plan) (z : Int) (r : Round.Raw) : Parts :=
  let sign := Sign.pick .auto ⟨decide (z < 0),decide (r.digits = 0)⟩
  let lead : Parts := if sign = .negative then [part "minusSign" [45]] else []
  lead ++ GroupDigits.numeral .auto 3 d.group d.point (r.layout 1 false) ++ suffix d p

def render (d : Data) (p : Plan) (z : Int) : Option Text := do
  let r ← Round.run .halfExpand (amount p z) p.slots
  guard (r.layout 1 false).wellFormed
  let t := (parts d p z r).flatMap Prod.snd
  guard (Strings.allowed t)
  return t

structure Formatted (d : Data) (p : Plan) (z : Int) (t : Text) : Prop where
  setup : Setup p
  exactInput : (amount p z).coefficient = if p.percent then z.natAbs * 100 else z.natAbs
  scaled : ∃ r, Round.Rounded .halfExpand (amount p z) p.slots r ∧
    (r.layout 1 false).WellFormed ∧
    (GroupDigits.groups .auto 3 (r.layout 1 false).whole).flatten = (r.layout 1 false).whole ∧
    (parts d p z r).flatMap Prod.snd = t
  valid : Text.Representable t

theorem formatted {d p z t} (ok : render d p z = some t) : Formatted d p z t := by
  obtain ⟨r,raw,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,shape,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  refine ⟨setup _,?_,⟨r,Round.rounded raw,Round.Body.sound ?_,
    GroupDigits.digitOrder (by decide) _ _,rfl⟩,Strings.allowed_iff.mp ?_⟩
  · unfold amount;split <;> first | rfl | exact Nat.mul_one _
  · unfold guard at shape
    split at shape
    · assumption
    · cases shape
  · unfold guard at valid
    split at valid
    · assumption
    · cases valid

theorem dataChange {site : Site} {d : Data} {p z t} (ok : render site.data p z = some t)
    (sep : d.group = site.data.group) (point : d.point = site.data.point)
    (gap : p.percent = true → d.percentGap = site.data.percentGap) :
    Formatted d p z t := by
  apply formatted
  have all (r : Round.Raw) : parts d p z r = parts site.data p z r := by
    unfold parts suffix
    rw [sep,point]
    cases yes : p.percent with
    | true => rw [gap yes]
    | false => rfl
  obtain ⟨r,hit,rest⟩ := Assign.bind_some_iff.mp ok
  unfold render
  rw [hit]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [all]
  exact rest

end JsProof.Objects.Intl.BigDecimal
