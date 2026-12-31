import ObjectIntlSpeedSpacingProbe

/-!
Independent presentation templates and the addUnitParts helper. Labels
come from the literal templates. The parts route folds empty arrays for
empty strings, as makePart does. Neither route assumes fixed spaces.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SpeedSpacing
open Values (Text)
open Speed
open Sign (Parts part)
def makePart (name : String) (s : Text) : Parts :=
  if s.isEmpty then [] else [part name s]

def addUnitParts (inside : Parts) (g : Spacing) (ns : Names) :=
  [makePart "unit" ns.front,makePart "literal" g.before,inside,
    makePart "literal" g.after,makePart "unit" ns.back].flatten

def interpolate (l w x) (g : Spacing) :=
  bmp (headLabel l w) ++ g.before ++ bmp (bodyText x) ++ g.after ++ bmp (footLabel l w)

theorem compose (l : Place) (w : Width) (x : Sample) (g : Spacing) :
    labels l.locale .speed w x g = ⟨(required l w).front,gaps w g,(required l w).back⟩ := by
  cases l <;> cases w <;> rfl

theorem make (k s) : makePart k s = field k s := by cases s <;> rfl

theorem add (l w x sp) :
    parts (Place.locale l) .speed w x sp =
    addUnitParts (x.numeral l.locale) (gaps w sp) (required l w) := by
  unfold parts addUnitParts
  rw [compose]
  simp only [Frame.showParts,Frame.left,Frame.right,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.append_assoc,make]

theorem body (l : Place) (x : Sample) : join (x.numeral l.locale) = bmp (bodyText x) := by
  cases l <;> cases x <;> rfl

theorem fieldText (name : String) (s : Text) : join (field name s) = s := by
  rw [← make]
  cases s with
  | nil => rfl
  | cons u t => exact List.append_nil _

theorem join_append (xs ys : Parts) : join (xs++ys) = join xs ++ join ys := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change p.snd ++ join (ps++ys) = (p.snd ++ join ps) ++ join ys
    rw [ih,List.append_assoc]

theorem expand (l w x sp) :
    rendered (Place.locale l) .speed w x sp = interpolate l w x (gaps w sp) := by
  unfold rendered parts interpolate
  rw [compose]
  simp only [Frame.showParts,Frame.left,Frame.right,join_append,fieldText,body,List.append_assoc]
  rfl

end JsProof.Objects.Intl.SpeedSpacing
