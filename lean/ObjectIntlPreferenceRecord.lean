import ObjectIntlPreferenceOperand
import ObjectIntlConstruction
import ObjectIntlLanguage

/-!
ECMA-402 §§15.1.1, 15.1.3 and 15.2. The supported bases have
no language aliases. The optional kf and kn slots are explicit capabilities.
The record always retains existing unmodified keywords, even when a getter
is not available. The extension order is hc, kf, kn.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Preference
open Values (Text)
open Options (ascii field)

inductive Field where
  | cycle | casing | numeric
  deriving Repr, DecidableEq, Lean.ToExpr

def Field.name : Field → String
  | .cycle => "hourCycle"
  | .casing => "caseFirst"
  | .numeric => "numeric"

structure Features where
  caseFirst : Bool
  numeric : Bool

def Features.available (f : Features) : Field → Bool
  | .cycle => true
  | .casing => f.caseFirst
  | .numeric => f.numeric

inductive Tag where
  | english | badCycle | oldCycle | lower | enabled
  deriving Repr, DecidableEq, Lean.ToExpr

def Tag.input : Tag → String
  | .english => "en"
  | .badCycle => "en-u-hc-h00"
  | .oldCycle => "en-u-hc-h12"
  | .lower => "en-u-kf-lower"
  | .enabled => "en-u-kn-true"

structure Entry where
  hc : Option Text := none
  kf : Option Text := none
  kn : Option Text := none
  deriving Repr, DecidableEq

def Tag.prior : Tag → Entry
  | .english => {}
  | .badCycle => {hc:=some (ascii "h00")}
  | .oldCycle => {hc:=some (ascii "h12")}
  | .lower => {kf:=some (ascii "lower")}
  | .enabled => {kn:=some []}

def part (key : String) : Option Text → Text
  | none => []
  | some s => 45 :: (ascii key ++ if s = [] then [] else 45 :: s)

def Entry.render (e : Entry) : Text :=
  let extension := part "hc" e.hc ++ part "kf" e.kf ++ part "kn" e.kn
  ascii "en" ++ if extension = [] then [] else ascii "-u" ++ extension

def Entry.get (e : Entry) : Field → Value
  | .cycle => (e.hc.map str).getD .undef
  | .casing => (e.kf.map str).getD .undef
  | .numeric => flag (decide (e.kn = some [] ∨ e.kn = some (ascii "true")))

def Entry.replace (e : Entry) (k : Field) (s : Text) : Entry :=
  let slot := some (if s = ascii "true" then [] else s)
  match k with
  | .cycle => {e with hc:=slot}
  | .casing => {e with kf:=slot}
  | .numeric => {e with kn:=slot}

def update (f : Features) (k : Field) (tag : Tag) (s : Option Text) : Entry :=
  if f.available k then
    match s with
    | some t => tag.prior.replace k t
    | none => tag.prior
  else tag.prior

inductive Initial : List Text → Entry → Prop where
  | none : Initial [] {}
  | hour : LocaleOptions.typePart x = true → Initial [ascii "u",ascii "hc",x] {hc:=some x}
  | casing : LocaleOptions.typePart x = true → Initial [ascii "u",ascii "kf",x] {kf:=some x}
  | numeric : Initial [ascii "u",ascii "kn",ascii "true"] {kn:=some []}

theorem interpreted (tag : Tag) :
    (Language.parts (ascii tag.input)).1 = ascii "en" ∧
    Initial (Language.parts (ascii tag.input)).2 tag.prior := by
  cases tag with
  | english => exact ⟨rfl,.none⟩
  | badCycle => exact ⟨rfl,.hour (x:=ascii "h00") rfl⟩
  | oldCycle => exact ⟨rfl,.hour (x:=ascii "h12") rfl⟩
  | lower => exact ⟨rfl,.casing (x:=ascii "lower") rfl⟩
  | enabled => exact ⟨rfl,.numeric⟩

theorem enabled {f : Features} {k} (ready : f.available k = true) (t : Tag) (value : Text) :
    update f k t (some value) = t.prior.replace k value := by
  rw [update,ite_eq_left ready]

theorem missing (f : Features) (k : Field) (t : Tag) : update f k t none = t.prior := by
  rw [update]; cases f.available k <;> rfl

theorem disabled {f : Features} {k} (no : f.available k = false) (t : Tag) (s : Option Text) :
    update f k t s = t.prior := by
  unfold update; rw [no]; rfl

def asWord (b : Bool) := ascii (if b then "true" else "false")
def asKeyword (v : Value) := (numeric v).map asWord

theorem converted_bool (b : Bool) (c : Strings.Codec) :
    c.asText (flag b) = some (.normal (asWord b)) := by cases b <;> rfl

theorem numeric_roundtrip (e : Entry) (b : Bool) :
    (e.replace .numeric (asWord b)).get .numeric = flag b := by cases b <;> rfl

theorem object_overrides (tag : Tag) (i : ObjectId) {f : Features} (kn : f.numeric = true) :
    (update f .numeric tag (asKeyword (.object i))).get .numeric = flag true := by
  rw [asKeyword,object_numeric,Option.map_some,enabled (show f.available .numeric = true from kn)]
  exact numeric_roundtrip _ _

theorem normalized : Tag.enabled.prior.render = ascii "en-u-kn" ∧
    Tag.enabled.prior.get .numeric = flag true ∧ Tag.lower.prior.get .numeric = flag false :=
  ⟨rfl,rfl,rfl⟩

theorem no_feature (tag : Tag) (s : Text) :
    update ⟨false,false⟩ .casing tag (some s) = tag.prior ∧
    update ⟨false,false⟩ .numeric tag (some s) = tag.prior := ⟨rfl,rfl⟩

end JsProof.Objects.Intl.Preference
