import ObjectIntlGroupingSetup

/-!
Use the common ComputeExponent and rounding machine, including the
Indian lakh and the unscaled German compact cases. Grouping applies to
the remaining whole digits after the selected scale and rounding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Grouping
open Sign (Parts)
open Options (ascii)
open Values (Text)

def Place.secondary : Place → Nat
  | .indian => 2
  | _ => 3

def Place.separator : Place → Text
  | .german => [46]
  | _ => [44]

def Place.scale (p : Place) (x : Setting) (m : Int) : Int :=
  if x.compactMode then match p with
    | .indian => if 5 ≤ m then 5 else if 3 ≤ m then 3 else 0
    | .american => Compact.power .en .short m
    | .german => Compact.power .de .short m
  else 0

def Place.suffix (p : Place) (e : Int) : Parts :=
  if e = 0 then [] else match p with
    | .indian => [Compact.label (ascii (if e = 5 then "L" else "K"))]
    | .american => Compact.suffix .en .short e
    | .german => Compact.suffix .de .short e

def layout (p : Place) (x : Setting) (r : Exponent.Result) :=
  let b := r.raw.layout 1 false
  GroupDigits.numeral x.mode p.secondary p.separator
    (if p = .german then [44] else [46]) b ++ p.suffix r.power

def render (p : Place) (x : Setting) (a : Amount) : Option Text := do
  let r ← Exponent.calculate (p.scale x) x.slots a.decimal
  guard ((r.raw.layout 1 false).wellFormed ∧ (r.raw.layout 1 false).fraction = [])
  return (layout p x r).flatMap Prod.snd

structure Formatted (p : Place) (x : Setting) (a : Amount) (s : Text) : Prop where
  scaled : ∃ r, Exponent.Scaled (p.scale x) x.slots a.decimal r ∧
    (r.raw.layout 1 false).WellFormed ∧ (r.raw.layout 1 false).fraction = [] ∧
    (GroupDigits.groups x.mode p.secondary (r.raw.layout 1 false).whole).flatten =
      (r.raw.layout 1 false).whole ∧
    (layout p x r).flatMap Prod.snd = s

theorem formatted {p x a s} (ok : render p x a = some s) : Formatted p x a s := by
  obtain ⟨r,result,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,test,eq⟩ := Assign.bind_some_iff.mp more
  cases eq
  have width : 0 < p.secondary := by cases p <;> decide
  unfold guard at test
  split at test
  next good =>
    exact ⟨⟨r,Exponent.calculated result,Round.Body.sound good.1,good.2,
      GroupDigits.digitOrder width _ _,rfl⟩⟩
  next => cases test

end JsProof.Objects.Intl.Grouping
