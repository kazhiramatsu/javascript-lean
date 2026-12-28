import Test262ComputedNumericUnique

/-!
A positive finite magnitude is formatted from a certified shortest coefficient. The admitted cap limits source token size only. Competing decimal spellings have no exponent or digit cap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedNumeric
open Values (Number Text)
open Values.Binary64 (units infinity distance)
open Decimal (Nearest point point_lt error scale)

def up : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def down : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n+1

theorem parts (s : Nat) (e : Int) :
    Decimal.parts s e = (s * 10^(up e),10^(down e)) := by
  cases e with
  | ofNat => rfl
  | negSucc => simp only [Decimal.parts,up,down,Nat.pow_zero,Nat.mul_one]

def magnitude (s : Nat) (e : Int) :=
  Decimal.rank (s * 10^(up e) * scale) (10^(down e))

theorem exact_rank (s : Nat) (e : Int) :
    Nearest (s * 10^(up e) * scale) (10^(down e)) (magnitude s e) :=
  Decimal.rank_nearest _ (Nat.pow_pos (by decide))

theorem number {s : Nat} {e : Int} (allowed : Decimal.admitted s e = true) (negative : Bool) :
    Decimal.ofParts negative s e = some (Number.fromMagnitude negative (magnitude s e)) := by
  obtain ⟨coeff,cap⟩ := (Decimal.admitted_iff s e).mp allowed
  apply (Decimal.ofParts_iff ..).mpr
  rw [parts]
  exact ⟨coeff,cap,Nat.pow_pos (by decide),_,exact_rank s e,rfl⟩

/-- The k significant digits come from the normalized input coefficient.
    A source with ambiguous shortest output does not enter this path. -/
def finite (negative : Bool) (s : Nat) (e : Int) : Option Text :=
  if Decimal.admitted s e then
    let k := (NumberText.digits s).length
    if down e ≤ 1074 + up e ∧ Digits k s ∧ Spacing (magnitude s e) k s (up e) (down e) then
      some (NumberText.signed negative (NumberText.layout (fixed s (up e) (down e))))
    else none
  else none

def UniqueText (negative : Bool) (m : Nat) (text : Text) :=
  ∃ k c u v, Shortest m k c u v ∧ v ≤ 1074+u ∧
    ∀ j s p q, Shortest m j s p q →
      j = k ∧ s = c ∧ p+v = u+q ∧ q ≤ 1074+p ∧
      NumberText.signed negative (NumberText.layout (fixed s p q)) = text

theorem finite_unique {negative s e text}
    (ok : finite negative s e = some text) :
    Decimal.ofParts negative s e = some (Number.fromMagnitude negative (magnitude s e)) ∧
    0 < magnitude s e ∧ magnitude s e < infinity ∧ UniqueText negative (magnitude s e) text := by
  rw [finite] at ok
  split at ok
  · rename_i admitted
    dsimp only at ok
    split at ok
    · rename_i ready
      cases ok
      obtain ⟨valid,digits,space⟩ := ready
      have own : Candidate (magnitude s e) (NumberText.digits s).length s (up e) (down e) :=
        ⟨digits,exact_rank s e⟩
      have best := own.shortest space
      refine ⟨number admitted _,space.1,space.2.1,_,_,_,_,best,valid,?_⟩
      intro j a p q other
      obtain ⟨len,coeff,exp⟩ := best.all space other
      have bound : q ≤ 1074+p := by
        have le := Nat.add_le_add_left valid p
        rw [exp,Nat.add_left_comm p 1074,Nat.add_comm p (up e),← Nat.add_assoc,
          Nat.add_comm 1074 (up e),Nat.add_assoc] at le
        exact Nat.le_of_add_le_add_left le
      exact ⟨len,coeff,exp,bound,congrArg (NumberText.signed negative) (best.layout space other)⟩
    · cases ok
  · cases ok

end JsProof.Test262.ComputedNumeric
