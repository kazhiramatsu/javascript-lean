import ObjectIntlLanguage
import ObjectIntlGetString

/-!
ECMA-402 §§15.1.1–2 and 15.5.15. Only ASCII case folding is
permitted in the subtag grammar. Formatting choices retain their exact
case. Type productions require one or more complete, nonempty parts,
each of length 3 to 8, with no singleton or extension syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleOptions
open Values (Text)
open Options (ascii field Getter)
open Language (digit lower)

inductive Kind where
  | language | script | region | variants | calendar | collation | weekday | cycle | casing | numbering
  deriving Repr, Lean.ToExpr, DecidableEq

def Kind.name : Kind → String
  | .language => "language"
  | .script => "script"
  | .region => "region"
  | .variants => "variants"
  | .calendar => "calendar"
  | .collation => "collation"
  | .weekday => "firstDayOfWeek"
  | .cycle => "hourCycle"
  | .casing => "caseFirst"
  | .numbering => "numberingSystem"

def Kind.key (k : Kind) := field k.name
def Kind.target (k : Kind) : Getter := ⟨k.key,true,false⟩

theorem reached (k : Kind) : k.target.reached .locale (Options.keys .locale) = true := by
  cases k <;> rfl

def split (s : Text) : List Text :=
  let (head, rest) := Language.parts s
  head::rest

def typePart (s : Text) :=
  s.all Language.alphaNum && decide (3 ≤ s.length ∧ s.length ≤ 8)
def inType (s : Text) := (split s).all typePart

def variants (seen : List Text) : List Text → Bool
  | [] => true
  | w::ws => Language.variant w && Language.fresh w seen && variants (w::seen) ws

inductive Variants : List Text → List Text → Prop where
  | endOf : Variants seen []
  | next : Language.variant w = true → Language.fresh w seen = true →
      Variants (w::seen) ws → Variants seen (w::ws)

theorem variants_iff {seen ws} : variants seen ws = true ↔ Variants seen ws := by
  induction ws generalizing seen with
  | nil => exact ⟨fun _ => .endOf,fun _ => rfl⟩
  | cons w ws ih =>
    rw [variants,Bool.and_eq_true,Bool.and_eq_true,ih]
    constructor
    · exact fun ⟨⟨fit,unused⟩,next⟩ => .next fit unused next
    · intro good
      cases good with | next fit unused next => exact ⟨⟨fit,unused⟩,next⟩

def weekday : Text → Text
  | [48] | [55] => ascii "sun"
  | [49] => ascii "mon"
  | [50] => ascii "tue"
  | [51] => ascii "wed"
  | [52] => ascii "thu"
  | [53] => ascii "fri"
  | [54] => ascii "sat"
  | s => s

def cycles := ["h11","h12","h23","h24"]
def casings := ["upper","lower","false"]
def listed (names : List String) (s : Text) := names.any (fun a => decide (ascii a = s))

def Kind.admits (k : Kind) (s : Text) :=
  match k with
  | .language => Language.language (s.map lower)
  | .script => Language.script (s.map lower)
  | .region => Language.region (s.map lower)
  | .variants => LocaleOptions.variants [] (split s)
  | .calendar | .collation | .numbering => inType s
  | .weekday => inType (LocaleOptions.weekday s)
  | .cycle => listed cycles s
  | .casing => listed casings s

def Kind.Valid (k : Kind) (s : Text) : Prop :=
  match k with
  | .language => Language.language (s.map lower) = true
  | .script => Language.script (s.map lower) = true
  | .region => Language.region (s.map lower) = true
  | .variants => Variants [] (split s)
  | .calendar | .collation | .numbering => inType s = true
  | .weekday => inType (LocaleOptions.weekday s) = true
  | .cycle => ∃ c ∈ cycles, ascii c = s
  | .casing => ∃ c ∈ casings, ascii c = s

theorem listed_iff {names s} : listed names s = true ↔ ∃ c ∈ names, ascii c = s := by
  induction names with
  | nil =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | cons c cs ih =>
    change (decide (ascii c = s) || listed cs s) = true ↔ _
    rw [Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (here|⟨t,mem,there⟩)
      · exact ⟨_,.head _,here⟩
      · exact ⟨_,.tail _ mem,there⟩
    · rintro ⟨t,mem,e⟩
      cases mem with
      | head => exact .inl e
      | tail _ more => exact .inr ⟨_,more,e⟩

theorem Kind.admits_iff {k : Kind} {s} : k.admits s = true ↔ k.Valid s := by
  cases k <;> first | exact Iff.rfl | exact variants_iff | exact listed_iff

theorem Kind.excludes {k : Kind} {s} (h : k.admits s = false) : ¬ k.Valid s := by
  intro valid
  rw [Kind.admits_iff.mpr valid] at h
  contradiction

end JsProof.Objects.Intl.LocaleOptions
