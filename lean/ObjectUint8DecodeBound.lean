import ObjectUint8DecodeStep

/-!
Every reachable pending quantum consists of sextets and fits the remaining capacity. Leaving the third digit pending already requires two writable bytes. Committing four digits requires three.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4136

namespace JsProof.Objects.Uint8Text.Base64
open JsProof.Values

def Pending.Valid (cap : Nat) : Pending → Prop
  | .start => True
  | .one a => a < 64
  | .two a b | .needPad a b | .padded2 a b => a < 64 ∧ b < 64
  | .three a b c | .padded3 a b c => a < 64 ∧ b < 64 ∧ c < 64 ∧ 2 ≤ cap

def Step.Valid (cap : Nat) : Step → Prop
  | .stop _ => True
  | .next p => p.Valid cap
  | .emit x y z => x < 256 ∧ y < 256 ∧ z < 256 ∧ 3 ≤ cap

variable {cap seen n : Nat} {p : Pending} {x y z : Nat} {r : Decoded}

theorem pad_valid (ok : p.Valid cap) : (padding p).Valid cap := by
  cases p <;> first | exact ok | exact True.intro

theorem accept_valid (ok : p.Valid cap) (space : cap ≠ 0) (digit : n < 64) :
    (accept cap n p).Valid cap := by
  cases p with
  | start => exact digit
  | one => exact And.intro ok digit
  | two a b =>
    rw [accept]
    split
    · exact True.intro
    next notOne =>
      have avail : 1 ≤ cap := Nat.pos_of_ne_zero space
      exact ⟨ok.1,ok.2,digit,Nat.lt_of_le_of_ne avail (Ne.symm notOne)⟩
  | three a b c =>
    rw [accept]
    split
    · exact True.intro
    next notTwo =>
      exact ⟨high_bound ok.1 ok.2.1,middle_bound _ ok.2.2.1,low_bound _ digit,
        Nat.lt_of_le_of_ne ok.2.2.2 (Ne.symm notTwo)⟩
  | _ => exact True.intro

theorem advance_valid (ok : p.Valid cap) (room : cap ≠ 0) :
    (advance url cap p u).Valid cap := by
  rw [advance]
  split
  · exact ok
  split
  · exact pad_valid ok
  split
  · exact True.intro
  next n hit => exact accept_valid ok room (digit_iff.mp hit).1

theorem halt_bound (bad : Bool) : Bounded n cap (halt bad) :=
  ⟨Nat.zero_le _,Nat.zero_le _,fun _ no => nomatch no⟩

theorem one_bound (legal : x < 256) (capacity : 1 ≤ cap) :
    Bounded n cap ⟨n,[x],false⟩ :=
  ⟨Nat.le_refl _,capacity,octets_cons.mpr ⟨legal,fun _ no => nomatch no⟩⟩

theorem two_bound (lo : x < 256) (hi : y < 256) (capacity : 2 ≤ cap) :
    Bounded n cap ⟨n,[x,y],false⟩ :=
  ⟨Nat.le_refl _,capacity,octets_cons.mpr
    ⟨lo,octets_cons.mpr ⟨hi,fun _ no => nomatch no⟩⟩⟩

theorem finish_bound (ok : p.Valid cap) (room : cap ≠ 0) :
    Bounded seen cap (finish mode seen p) := by
  have left : 1 ≤ cap := Nat.pos_of_ne_zero room
  cases p with
  | start => exact ⟨Nat.le_refl _,Nat.zero_le _,fun _ no => nomatch no⟩
  | one | needPad => exact halt_bound _
  | two | padded2 =>
    rw [finish]
    split <;> first | exact halt_bound _ | exact one_bound (high_bound ok.1 ok.2) left
  | three a b c | padded3 a b c =>
    rw [finish]
    split <;> first | exact halt_bound _ | exact two_bound (high_bound ok.1 ok.2.1) (middle_bound b ok.2.2.1) ok.2.2.2

theorem commit_bound (ok : Step.Valid cap (.emit x y z)) (rest : Bounded n (cap-3) r) :
    Bounded (seen+n) cap (commit seen x y z r) := by
  obtain ⟨hx,hy,hz,fits⟩ := ok
  refine ⟨Nat.add_le_add_left rest.chars seen,?_,octets_cons.mpr
    ⟨hx,octets_cons.mpr ⟨hy,octets_cons.mpr ⟨hz,rest.octets⟩⟩⟩⟩
  exact Nat.le_trans (Nat.add_le_add_right rest.writes 3)
    (Nat.le_of_eq (Nat.sub_add_cancel fits))

end JsProof.Objects.Uint8Text.Base64
