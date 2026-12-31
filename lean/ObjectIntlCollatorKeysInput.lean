import ObjectIntlCollatorKeys
import ObjectIntlResolved

/-!
Small independent projections of LanguageTag and
LookupMatchingLocaleByBestFit. A private-use tail is not a Unicode
extension. Extension attributes are parsed but never carried to the
list of supported keywords in ResolveLocale.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorKeys
open Values (Text)
open Options (ascii)
open Numeral (Catalog Pick)

structure Request where
  base : Text
  ext : Option Text
  deriving Lean.ToExpr, Repr, DecidableEq

def key (axis : Axis) : List Text → Option Text
  | [k] => if axis = .kn ∧ k = ascii "kn" then some (ascii "true") else none
  | [k,v] => if k = ascii axis.tag ∧ axis.valid v then some v else none
  | _ => none

def input (axis : Axis) (s : Text) : Option Request := do
  guard (!Language.rejected s)
  let (base,words) := Language.parts s
  guard (LocaleOptions.listed ["de","en"] base)
  if words = ["x","u","co","phonebk"].map ascii then
    return ⟨s.map Language.lower,none⟩
  let u::tail := words | none
  guard (u = ascii "u")
  let tail := match tail with
    | a::rest => if a = ascii "attrval" then rest else tail
    | [] => []
  return ⟨base,some (← key axis tail)⟩

theorem privateUse :
    input .co (ascii "de-x-u-co-phonebk") =
      some ⟨ascii "de-x-u-co-phonebk",none⟩ := rfl

theorem ignoredAttribute :
    input .co (ascii "de-u-attrval-co-phonebk") =
    input .co (ascii "de-u-co-phonebk") := rfl

theorem canonical :
    input .kn (ascii "en-u-kn-true") = input .kn (ascii "en-u-kn") := rfl

structure Trial where
  axis : Axis
  base : Text
  extension : Text
  option : Literal
  deriving Lean.ToExpr, Repr

def Trial.read (a : Axis) (s : Text) (opt : Literal) : Option Trial := do
  let some ⟨b,some ext⟩ := input a s | none
  guard (opt.accepted a)
  return ⟨a,b,ext,opt⟩

/-- The membership hypotheses can be checked with independent
single-option requests. The conditional theorem does not require any
fixed default for numeric or caseFirst when the extension is supported. -/
def admits (b : Text) : Axis → Text → Bool
  | .co => fun s => decide (b = ascii "de") && LocaleOptions.listed ["eor","phonebk"] s
  | .kf => Axis.valid .kf
  | .kn => Axis.valid .kn

def Trial.projection (t : Trial) : Pick :=
  let requested := admits t.base t.axis t.extension
  let selected := if requested then t.extension else []
  let override := t.option.option
  if override ≠ selected ∧ admits t.base t.axis override then ⟨override,false⟩
  else ⟨selected,requested⟩

def Trial.result (t : Trial) := answer t.base t.axis t.projection

def Trial.apply (t : Trial) (d : Data) :=
  d.result .sort t.base t.axis (some t.extension) (some t.option.option)

def Trial.ready (t : Trial) :=
  (decide (t.axis = .co) || admits t.base t.axis t.extension) &&
  t.option.accepted t.axis

structure Agrees (d : Data) (t : Trial) : Prop where
  locale : d.best t.base = t.base
  request : (d.rows .sort t.base t.axis).supports t.extension = admits t.base t.axis t.extension
  option : (d.rows .sort t.base t.axis).supports t.option.option = admits t.base t.axis t.option.option

theorem staged {d t} (yes : Trial.ready t = true) (data : Agrees d t) :
    Numeral.stage (d.rows .sort t.base t.axis) (some t.extension) =
      ⟨if admits t.base t.axis t.extension then t.extension else [],
        admits t.base t.axis t.extension⟩ := by
  rw [Numeral.stage,data.request]
  cases available : admits t.base t.axis t.extension with
  | true => rfl
  | false =>
    rw [Trial.ready,Bool.and_eq_true,available,Bool.or_false] at yes
    rw [of_decide_eq_true yes.1]
    change Pick.mk (d.rows .sort t.base .co).defaultSystem false = _
    rw [d.null]; rfl

theorem agrees {d t} (yes : Trial.ready t = true) (data : Agrees d t) :
    t.apply d = t.result := by
  unfold Trial.apply Data.result Trial.result
  dsimp only
  rw [data.locale,pick,staged yes data,Numeral.revise,data.option]
  rfl

def projected (b : Text) : Axis → Catalog
  | .co => ⟨[],fun s => decide (s = []) || admits b .co s,rfl⟩
  | .kf => ⟨ascii "false",admits b .kf,rfl⟩
  | .kn => ⟨ascii "false",admits b .kn,rfl⟩

def sample : Data where
  best := id
  rows := fun _ => projected
  null := fun _ _ => rfl
  standard := by
    intro _ b
    cases eq : decide (b = ascii "de") <;> unfold projected <;> dsimp only [admits] <;> rw [eq] <;> rfl
  search := by
    intro _ b
    cases eq : decide (b = ascii "de") <;> unfold projected <;> dsimp only [admits] <;> rw [eq] <;> rfl

def feasible (t : Trial) :=
  ((projected t.base t.axis).supports t.extension == admits t.base t.axis t.extension) &&
    ((projected t.base t.axis).supports t.option.option == admits t.base t.axis t.option.option)

theorem exampleData {t} (yes : feasible t = true) : Agrees sample t := by
  rw [feasible,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at yes
  exact ⟨rfl,yes.1,yes.2⟩

end JsProof.Objects.Intl.CollatorKeys
