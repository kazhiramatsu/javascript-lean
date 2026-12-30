import ObjectIntlCanonicalTag

/-!
ECMA-402 §§12.5.1–2. Strict hyphens delimit calendar subtags. A language code omits extensions and private use. Its variants must be distinct after ASCII folding. Table 19 is case-sensitive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayCode
open Values (Text)
open Language (parts variant fresh script region skip language field)
open Options (ascii)

inductive Category where
  | calendar | dateTimeField | region | language
  deriving Repr, Lean.ToExpr, DecidableEq

def Category.name : Category → String
  | .calendar => "calendar"
  | .dateTimeField => "dateTimeField"
  | .region => "region"
  | .language => "language"

def dateFields := ["era","year","quarter","month","weekOfYear","weekday","day","dayPeriod",
  "hour","minute","second","timeZoneName"].map ascii

def component (w : Text) := field w && decide (3 ≤ w.length)
def calendarWords (s : Text) := (parts s).1 :: (parts s).2
def rest (s : Text) := skip region (skip script (parts s).2)
def variants (seen : List Text) : List Text → Bool
  | [] => true
  | w::ws => variant w && fresh w seen && variants (w::seen) ws

def wellFormed : Category → Text → Bool
  | .calendar,s => (calendarWords s).all component
  | .dateTimeField,s => Canonical.admitted s dateFields
  | .region,s => region (s.map Language.lower)
  | .language,s => language (parts s).1 && variants [] (rest s)

inductive Variants : List Text → List Text → Prop where
  | done : Variants seen []
  | next : variant w = true → fresh w seen = true → Variants (w::seen) ws →
      Variants seen (w::ws)

theorem variants_iff {vs ws} : variants vs ws = true ↔ Variants vs ws := by
  induction ws generalizing vs with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons w ws ih =>
    rw [variants,Bool.and_eq_true,Bool.and_eq_true,ih]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => .next a b c,fun v => by cases v;exact ⟨⟨by assumption,by assumption⟩,by assumption⟩⟩

def Valid : Category → Text → Prop
  | .calendar,s => ∀ w ∈ calendarWords s, field w = true ∧ 3 ≤ w.length
  | .dateTimeField,s => s ∈ dateFields
  | .region,s => region (s.map Language.lower) = true
  | .language,s => language (parts s).1 = true ∧ Variants [] (rest s)

theorem accepts {s xs} (member : s ∈ xs) : Canonical.admitted s xs = true := by
  induction member with
  | head =>
    rw [Canonical.admitted,List.any_cons,Bool.or_eq_true]
    exact .inl (decide_eq_true rfl)
  | tail x _ ih =>
    rw [Canonical.admitted,List.any_cons,Bool.or_eq_true]
    exact .inr ih

theorem component_iff {s} : component s = true ↔ field s = true ∧ 3 ≤ s.length := by
  rw [component,Bool.and_eq_true,decide_eq_true_eq]

theorem wellFormed_iff {t s} : wellFormed t s = true ↔ Valid t s := by
  cases t with
  | dateTimeField => exact ⟨Canonical.admits,accepts⟩
  | region => exact Iff.rfl
  | language => rw [wellFormed,Valid,Bool.and_eq_true,variants_iff]
  | calendar =>
    rw [wellFormed,Valid,Values.checked_all]
    exact ⟨fun all w mem => component_iff.mp (all w mem),fun all w mem => component_iff.mpr (all w mem)⟩

theorem malformed_iff {t s} : wellFormed t s = false ↔ ¬ Valid t s := by
  rw [← wellFormed_iff]
  exact Bool.eq_false_iff

end JsProof.Objects.Intl.DisplayCode
