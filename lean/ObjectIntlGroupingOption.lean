import ObjectIntlGroupDigits

/-!
ECMA-402 (2026) §§9.2.12 and 16.1.1. The string continuation represents
successful ToString on the truthy branch. Only this branch can reject a
converted string. The fallback depends on whether notation is compact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Grouping
open Values (Text)
open Options (ascii)
open GroupDigits (Mode)
open ArrayCallback (boolean truth)

def fallback (compact : Bool) : Mode := if compact then .min2 else .auto

def stringMode (compact : Bool) (t : Text) : Option Mode :=
  if t = ascii "true" ∨ t = ascii "false" then some (fallback compact)
  else if t = ascii "always" then some .always
  else if t = ascii "auto" then some .auto
  else if t = ascii "min2" then some .min2
  else none

def get (compact : Bool) (v : Value) (spelling : Text) : Option Mode :=
  if v = .undef then some (fallback compact)
  else if v = boolean true then some .always
  else if !truth v then some .never
  else stringMode compact spelling

def result : Mode → Value
  | .never => boolean false
  | .always => Sign.string "always"
  | .auto => Sign.string "auto"
  | .min2 => Sign.string "min2"

inductive Selected (compact : Bool) (v : Value) (s : Text) : Option Mode → Prop where
  | missing : v = .undef → Selected compact v s (some (fallback compact))
  | enabled : v = boolean true → Selected compact v s (some .always)
  | disabled : v ≠ .undef → truth v = false → Selected compact v s (some .never)
  | converted : v ≠ .undef → v ≠ boolean true → truth v = true →
      Selected compact v s (stringMode compact s)

theorem selected (compact v spelling) : Selected compact v spelling (get compact v spelling) := by
  unfold get
  split
  next absent => exact .missing absent
  next defined =>
    split
    next high => exact .enabled high
    next other =>
      split
      next low => exact .disabled defined (Bool.not_eq_true' _ |>.mp low)
      next high =>
        have yes : truth v = true := by
          cases h : truth v with
          | true => rfl
          | false => rw [h] at high;exact False.elim (high rfl)
        exact .converted defined other yes

theorem omitted (c : Bool) (s : Text) : get c .undef s = some (fallback c) := rfl

theorem true_string (c : Bool) :
    get c (Sign.string "true") (ascii "true") = some (fallback c) ∧
    get c (boolean true) [] = some .always ∧ fallback c ≠ .always :=
  ⟨rfl,rfl,by cases c <;> decide⟩

theorem false_string (c : Bool) :
    get c (Sign.string "false") (ascii "false") = some (fallback c) ∧
    get c (boolean false) [] = some .never ∧ fallback c ≠ .never :=
  ⟨rfl,rfl,by cases c <;> decide⟩

theorem invalid {c v s} (h : get c v s = none) : v ≠ .undef ∧ v ≠ boolean true ∧
    truth v = true ∧ s ≠ ascii "true" ∧ s ≠ ascii "false" ∧ s ≠ ascii "auto" ∧
    s ≠ ascii "always" ∧ s ≠ ascii "min2" := by
  unfold get at h
  split at h
  next => cases h
  next defined =>
    split at h
    next => cases h
    next other =>
      split at h
      next => cases h
      next positive =>
        have yes : truth v = true := by
          cases e : truth v with
          | true => rfl
          | false => rw [e] at positive;exact False.elim (positive rfl)
        unfold stringMode at h
        split at h
        next => cases h
        next neither =>
          split at h
          next => cases h
          next always =>
            split at h
            next => cases h
            next auto =>
              split at h
              next => cases h
              next min2 => exact ⟨defined,other,yes,fun same => neither (.inl same),
                fun same => neither (.inr same),auto,always,min2⟩

end JsProof.Objects.Intl.Grouping
