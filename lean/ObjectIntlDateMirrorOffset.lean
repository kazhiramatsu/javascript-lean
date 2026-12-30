import ObjectTemporalTags

/-!
ECMA-262 UTCOffset and ECMA-402 §11.1.2 support ASCII signs, a two-digit hour and optionally a two-digit minute. A second MinuteSecond node always throws, including explicit zero seconds. This subgrammar describes exactly the numeric offsets that can survive that check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateMirror
open Values (Text)
open Temporal.ISO (Digits digits_iff two sign zoneOffset)

inductive Minute : Text → Nat → Prop where
  | absent : Minute [] 0
  | compact : Digits 2 0 t m [] → Minute t m
  | colon : Digits 2 0 t m [] → Minute (58::t) m

inductive Sign : Text → Bool → Text → Prop where
  | positive : Sign (43::t) false t
  | negative : Sign (45::t) true t

theorem sign_iff {s n t} : sign s = some (n,t) ↔ Sign s n t := by
  constructor
  · intro h
    cases s with
    | nil => cases h
    | cons c cs =>
      if pos : c = 43 then
        cases pos;cases h;exact .positive
      else if neg : c = 45 then
        cases neg;cases h;exact .negative
      else
        delta Temporal.ISO.sign Temporal.ISO.sign.match_1 at h
        dsimp only at h
        rw [dite_eq_right pos,dite_eq_right neg] at h
        cases h
  · intro h;cases h <;> rfl

def tail : Text → Option Nat
  | [] => some 0
  | x::xs => do
    let (m,[]) ← two (if x = 58 then xs else x::xs) | none
    return m

theorem tail_iff {s m} : tail s = some m ↔ Minute s m := by
  constructor
  · intro ok
    cases s with
    | nil => cases ok;exact .absent
    | cons x xs =>
      rw [tail] at ok
      split at ok
      next yes =>
        cases yes
        cases h : two xs with
        | none => rw [h] at ok;cases ok
        | some z =>
          obtain ⟨n,rest⟩ := z
          rw [h] at ok
          cases rest with
          | cons => cases ok
          | nil => cases ok;exact .colon (digits_iff.mp h)
      next no =>
        cases h : two (x::xs) with
        | none => rw [h] at ok;cases ok
        | some z =>
          obtain ⟨n,rest⟩ := z
          rw [h] at ok
          cases rest with
          | cons => cases ok
          | nil => cases ok;exact .compact (digits_iff.mp h)
  · intro ok
    cases ok with
    | absent => rfl
    | colon h =>
      rw [tail,ite_eq_left rfl,show two _ = some (_,[]) from digits_iff.mpr h]
      rfl
    | compact h =>
      cases h with
      | @step u _ _ us _ _ good more =>
        have no : u ≠ 58 := Nat.ne_of_lt (Nat.lt_succ_of_le good.2)
        rw [tail,ite_eq_right no,show two (u::us) = some (_,[]) from digits_iff.mpr (.step good more)]
        rfl

def number (neg : Bool) (h m : Nat) :=
  let mins : Int := h * 60 + m
  if neg then -mins else mins

inductive Numeric : Text → Int → Prop where
  | utc : Sign s neg t → Digits 2 0 t h u → Minute u m →
      h < 24 → m < 60 → Numeric s (number neg h m)

def combine (s : Text) : Option Int := do
  let (neg,t) ← sign s
  let (h,u) ← two t
  let m ← tail u
  guard (h < 24 ∧ m < 60)
  return number neg h m

theorem bridge (s) : zoneOffset s = combine s := by
  unfold zoneOffset combine
  cases sign s with
  | none => rfl
  | some result =>
    obtain ⟨n,t⟩ := result
    dsimp only [Bind.bind,Option.bind]
    cases two t with
    | none => rfl
    | some result =>
      obtain ⟨h,u⟩ := result
      cases u with
      | nil => rfl
      | cons c cs =>
        dsimp only [Bind.bind,Option.bind]
        if eq : c = 58 then
          cases eq
          rw [tail,ite_eq_left rfl]
          dsimp only [Bind.bind,Option.bind]
          cases two cs with
          | none => rfl
          | some pair =>
            obtain ⟨m,v⟩ := pair
            cases v <;> rfl
        else
          rw [tail,ite_eq_right eq]
          dsimp only [Bind.bind,Option.bind]
          delta Temporal.ISO.zoneOffset.match_1
          dsimp only
          rw [dite_eq_right eq]
          cases two (c::cs) with
          | none => rfl
          | some pair =>
            obtain ⟨m,v⟩ := pair
            cases v <;> rfl

theorem offset_iff {s n} : zoneOffset s = some n ↔ Numeric s n := by
  rw [bridge,combine]
  constructor
  · intro ok
    cases sig : sign s with
    | none => rw [sig] at ok;cases ok
    | some p =>
      obtain ⟨neg,t⟩ := p
      rw [sig] at ok
      dsimp only [Bind.bind,Option.bind] at ok
      cases hh : two t with
      | none => rw [hh] at ok;cases ok
      | some p =>
        obtain ⟨h,u⟩ := p
        rw [hh] at ok
        dsimp only at ok
        cases mm : tail u with
        | none => rw [mm] at ok;cases ok
        | some m =>
          rw [mm] at ok
          dsimp only at ok
          if yes : h < 24 ∧ m < 60 then
            rw [guard,ite_eq_left yes] at ok
            cases ok
            exact .utc (sign_iff.mp sig) (digits_iff.mp hh) (tail_iff.mp mm) yes.1 yes.2
          else
            rw [guard,ite_eq_right yes] at ok
            cases ok
  · intro h
    cases h with
    | @utc neg t h u m signed hh mm hl ml =>
      rw [sign_iff.mpr signed]
      dsimp only [Bind.bind,Option.bind]
      rw [show two t = some (h,u) from digits_iff.mpr hh]
      dsimp only
      rw [tail_iff.mpr mm]
      dsimp only
      rw [guard,ite_eq_left (show h < 24 ∧ m < 60 from ⟨hl,ml⟩)]
      rfl

end JsProof.Objects.Intl.DateMirror
