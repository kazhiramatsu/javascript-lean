import ObjectIntlTestOptionsSelection

/-!
Project an optional kf field or a pattern selected by BestFitFormatMatcher.
A timeZoneName may be missing. When present, this profile restricts its
matched width to short or long, a genuine data condition. The fallback
for kf may be any case-first value, including false as a string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TestOptions
open Values (Text)
open Options (ascii)
open Options.Choice (textValue)
open TestString (Input)

/-- The constructors expose one key with type-dependent rules. kf may
be omitted entirely, or available with all three values in this locale.
The result for a date-time field is chosen by a locale pattern, which
need not match the input exactly. -/
inductive Projected : TextKey → Option Text → Option Text → Prop where
  | unsupported : Projected .caseFirst requested none
  | explicit : Projected .caseFirst (some t) (some t)
  | defaultCase : s ∈ TextKey.caseFirst.choices → Projected .caseFirst none (some (ascii s))
  | omitted : Projected (.field c) requested none
  | matched : s ∈ (TextKey.field c).choices → Projected (.field c) requested (some (ascii s))

def permitted : TextKey → Option Text → Prop
  | .field .zone, some t => t = ascii "short" ∨ t = ascii "long"
  | _, _ => True

def listed (k : TextKey) (t : Text) := k.tests.any fun s => decide (ascii s = t)

def agreesText (k : TextKey) (request result : Option Text) : Prop :=
  match result with
  | none => True
  | some x =>
    match k, request with
    | .caseFirst, some t => x = t
    | _, _ => listed k x = true

theorem listedFor {k s} (selected : s ∈ TextKey.choices k)
    (valid : permitted k (some (ascii s))) : listed k (ascii s) = true := by
  have all (j : TextKey) (notZone : j ≠ .field .zone) :
      j.choices.all (fun v => listed j (ascii v)) = true := by
    cases j with
    | caseFirst => rfl
    | field c => cases c <;> first | rfl | exact False.elim (notZone rfl)
  by_cases zone : k = .field .zone
  · subst k
    rcases valid with h | h <;> rw [h] <;> rfl
  · exact (Values.checked_all ..).mp (all k zone) s selected

theorem zoneRestriction {v t} :
    agreesText (.field .zone) v (some t) ↔ permitted (.field .zone) (some t) := by
  change ((decide (ascii "short" = t) || (decide (ascii "long" = t) || false)) = true) ↔ _
  rw [Bool.or_false,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => h.imp Eq.symm Eq.symm,fun h => h.imp Eq.symm Eq.symm⟩

def Consistent (k : TextKey) (v : Option Text) :=
  ∀ result, Projected k v result → permitted k result →
    ResultField.Fresh k.key (result.map textValue) ∧ agreesText k v result

theorem consistent (k : TextKey) (v : Option Text) : Consistent k v := by
  intro result exposed data
  refine ⟨ResultField.fresh ..,?_⟩
  cases exposed with
  | unsupported | omitted => exact True.intro
  | explicit => rfl
  | defaultCase mem | matched mem => exact listedFor mem data


end JsProof.Objects.Intl.TestOptions
