import ObjectIntlPlainNumberOptions

/-!
FormatNumeric to decimal parts under the English CLDR data contract.
Both signs of zero survive ToRawFixed. Percent scales before rounding.
The service returns UTF-16 code units with sign and separators intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PlainNumber
open Values (Text)
open Sign (part Parts)
open BigDecimal (Data)
def english := BigDecimal.Site.us.data

def scale (p : Plan) (x : Round.Decimal) : Round.Decimal :=
  if p = .percent then {x with coefficient:=x.coefficient*100} else x

def digits (d : Data) (p : Plan) (x : Round.Decimal) (r : Round.Raw) : Parts :=
  let sign := Sign.pick .auto ⟨x.negative,decide (r.digits = 0)⟩
  let start := Sign.decorate (Sign.profile .en) .plain sign []
  let ending := if p = .percent then BigDecimal.suffix d (.significant true) else []
  start ++ GroupDigits.numeral .auto 3 d.group d.point (r.layout 1 false) ++ ending

def partition (d : Data) (p : Plan) (x : Round.Decimal) : Option Parts := do
  let raw ← Round.run .halfExpand (scale p x) p.slots
  guard (raw.layout 1 false).wellFormed
  let parts := digits d p x raw
  guard (Strings.allowed (parts.flatMap Prod.snd))
  return parts

def render (d : Data) (p : Plan) (x : Round.Decimal) : Option Text :=
  (partition d p x).map (fun ps => ps.flatMap Prod.snd)

structure FormatOf (d : Data) (p : Plan) (x : Round.Decimal) (s : Text) : Prop where
  options : Setup p
  percent : p = .percent → scale p x = ⟨x.negative,x.coefficient*100,x.places⟩
  plain : p ≠ .percent → scale p x = x
  sign : (scale p x).negative = x.negative
  rounded : ∃ r, Round.Rounded .halfExpand (scale p x) p.slots r ∧
    (r.layout 1 false).WellFormed ∧
    (GroupDigits.groups .auto 3 (r.layout 1 false).whole).flatten = (r.layout 1 false).whole ∧
    partition d p x = some (digits d p x r) ∧ (digits d p x r).flatMap Prod.snd = s
  valid : Text.Representable s

theorem formatted {d p x s} (ok : render d p x = some s) : FormatOf d p x s := by
  cases parts : partition d p x with
  | none => rw [render,parts] at ok;contradiction
  | some ys =>
    rw [render,parts] at ok
    cases ok
    have produced := parts
    obtain ⟨r,run,more⟩ := Assign.bind_some_iff.mp parts
    obtain ⟨_,ready,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,fits,last⟩ := Assign.bind_some_iff.mp more
    cases last
    refine ⟨setup _,fun eq => by rw [scale,ite_eq_left eq],
      fun ne => by rw [scale,ite_eq_right ne],by cases p <;> rfl,
      ⟨r,Round.rounded run,Round.Body.sound ?_,GroupDigits.digitOrder (by decide) _ _,
        produced,rfl⟩,Strings.allowed_iff.mp ?_⟩
    · unfold guard at ready
      split at ready
      · assumption
      · cases ready
    · unfold guard at fits
      split at fits
      · assumption
      · cases fits

theorem sameData {d p x s} (ok : render english p x = some s)
    (sep : d.group = english.group) (point : d.point = english.point)
    (pct : p = .percent → d.percentGap = english.percentGap) :
    FormatOf d p x s := by
  apply formatted
  have layout (r : Round.Raw) : digits d p x r = digits english p x r := by
    by_cases yes : p = .percent
    · unfold digits BigDecimal.suffix
      rw [sep,point,pct yes]
    · unfold digits
      rw [sep,point,ite_eq_right yes,ite_eq_right yes]
  unfold render partition at ok ⊢
  cases found : Round.run .halfExpand (scale p x) p.slots with
  | none => rw [found] at ok; contradiction
  | some r =>
    rw [found] at ok
    dsimp only [Option.bind_eq_bind,Option.bind] at ok ⊢
    rw [layout]
    exact ok

end JsProof.Objects.Intl.PlainNumber
