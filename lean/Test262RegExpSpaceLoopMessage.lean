import Test262RegExpSpaceLoopCall
import ObjectRegExpSpaceIndex

/-! The diagnostic argument is evaluated on success as well as
failure. For exact unsigned 16-bit integers, use their canonical
base-ten index spelling. Prove the decimal grammar, denoted integer
and a conservative size bound before concatenating either message. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpSpaceLoop
open Objects
open Values (Text Number)
open StringScripts (World)
open RegExpSweep (Input)

def digits (n : Nat) := (Nat.toDigits 10 n).map Char.toNat

theorem tail (path : DecimalTail n s m) (positive : 0 < n) :
    Text.Valid s ∧ n + s.length ≤ m := by
  induction path with
  | done => exact ⟨fun _ h => (by cases h),Nat.le_refl _⟩
  | @more u n rest m lo hi _ ih =>
    have step : n+1 ≤ 10*n+(u-48) := by
      have bound := Nat.mul_le_mul_right n (show 2 ≤ 10 from by decide)
      rw [Nat.two_mul] at bound
      exact Nat.le_trans (Nat.add_le_add_left positive _)
        (Nat.le_trans bound (Nat.le_add_right ..))
    obtain ⟨ok,room⟩ := ih (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) step)
    constructor
    · intro c h
      cases h with
      | head => exact Nat.lt_of_le_of_lt hi (by decide)
      | tail _ mem => exact ok _ mem
    · rw [List.length_cons,Nat.add_comm rest.length,← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_right step _) room

theorem valid_decimal (read : Key.IsArrayIndex (.string s) n) (small : n < 65536) :
    Text.Valid s ∧ s.length ≤ 65536 := by
  cases s with
  | nil => exact False.elim read.2
  | cons c cs =>
    rcases read.2 with ⟨a,b,_⟩ | ⟨pos,lo,rest⟩
    · subst c cs
      exact ⟨fun _ h => (by cases h with
        | head => decide
        | tail _ impossible => cases impossible),by decide⟩
    · have nz : 0 < c-48 := Nat.sub_pos_of_lt pos
      obtain ⟨ok,bound⟩ := tail rest nz
      constructor
      · intro u h
        cases h with
        | head => exact Nat.lt_of_le_of_lt lo (by decide)
        | tail _ mem => exact ok _ mem
      · exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left ..) bound)) small

def safeText (s : Text) := Strings.allowed s && decide (s.length ≤ 65536)

def Message (s : Text) (n : Nat) (h : World) :=
  (Number.ofNat n).finiteUnits = some (false,n * 2^1074) ∧
    Key.IsArrayIndex (.string (digits n)) n ∧
    Strings.allowed (s ++ digits n) = true ∧
    Input.Evaluated h (.add s (digits n)) (s ++ digits n)

theorem message (safe : safeText s = true) (small : n < 65536) (h : World) :
    Message s n h := by
  obtain ⟨text,bound⟩ := Bool.and_eq_true_iff.mp safe
  have read : Key.IsArrayIndex (.string (digits n)) n :=
    (Key.arrayIndex_iff _ _).mp (Arrays.indexKey_parses
      (Nat.lt_trans small (show 65536 < Arrays.maxLength by decide)))
  obtain ⟨ok,room⟩ := valid_decimal read small
  have fits : Strings.allowed (s ++ digits n) = true := by
    apply Strings.allowed_iff.mpr
    refine ⟨Text.valid_append.mpr ⟨(Strings.allowed_iff.mp text).1,ok⟩,?_⟩
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add (of_decide_eq_true bound) room) (by decide)
  exact ⟨(Strings.Series.single small).1,read,fits,
    Input.evaluated (t := .add s (digits n)) fits h⟩

end JsProof.Test262.RegExpSpaceLoop
