import Test262StringBracedPadding

/-! Doubling loops on nonempty texts. The stopping comparison is
binary64, and substring receives the original two numeric arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceMath
open Objects
open Values (Text Number Datum)
open StringScripts (World)
open Strings.Build (copies copies_length copies_valid)
open Objects.Compound.Power (Engine ExactAt Inputs)

open StringBraced (arg text)

theorem append (s : Text) (a b : Nat) :
    copies s (a+b) = copies s a ++ copies s b := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

inductive Growth (seed : Text) (target : Nat) : Nat → Text → Prop where
  | beginLoop : Text.Representable seed → Growth seed target 0 seed
  | more : Growth seed target k s →
      (Number.ofNat s.length).lt (.ofNat target) = true →
      Text.Representable (s ++ s) → Growth seed target (k+1) (s ++ s)

theorem growth (good : Text.Valid seed) (positive : 0 < seed.length)
    (bound : target ≤ 9007199254740991) (fits : seed.length * 2^k ≤ target) :
    Growth seed target k (copies seed (2^k)) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,copies,copies,List.append_nil]
    rw [Nat.pow_zero,Nat.mul_one] at fits
    exact .beginLoop ⟨good,Nat.le_trans fits bound⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add] at fits
    have pos : 0 < seed.length * 2^k := Nat.mul_pos positive (Nat.pow_pos (by decide))
    have less := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) fits
    rw [Nat.pow_succ,Nat.mul_two,append]
    refine .more (ih (Nat.le_of_lt less)) ?_ ?_
    · rw [Number.natural_lt_bound _ (Nat.le_trans bound (by decide)),copies_length]
      exact decide_eq_true less
    · refine ⟨Text.valid_append.mpr ⟨copies_valid good _,copies_valid good _⟩,?_⟩
      rw [List.length_append,copies_length]
      exact Nat.le_trans fits bound

theorem full (s : Text) :
    Strings.Segment.substring.answer s (.natural 0) (some (.natural s.length)) = s := by
  change (s.drop (min (min s.length 0) (min s.length s.length))).take
    (max (min s.length 0) (min s.length s.length) -
      min (min s.length 0) (min s.length s.length)) = _
  rw [Nat.min_zero,Nat.min_self,Nat.zero_min,Nat.zero_max,
    Nat.sub_zero,List.drop_zero,List.take_length]

def Cropped (h : World) (s : Text) (n : Nat) :=
  (Strings.Position.span .substring).run StringCalls.ops h (text s) [arg 0,arg n] =
    some ⟨.normal (.text s),h,[.text (text s) (.normal s),.number (arg 0) (.normal (.ofNat 0)),
      .number (arg n) (.normal (.ofNat n))]⟩

theorem cropped (h : World) (ok : Text.Representable s)
    (size : s.length = n) (exact : ArraySearch.truncate (.ofNat n) = .natural n) :
    Cropped h s n := by
  cases size
  apply (Strings.span_iff .substring (text s) (args := [arg 0,arg s.length])
    (v := arg s.length) rfl).mpr
  refine ⟨rfl,s,h,.ofNat 0,h,.ofNat s.length,
    Strings.MatchCreation.primitive (Strings.allowed_iff.mpr ok) _ _,rfl,rfl,?_,rfl⟩
  rw [exact,show ArraySearch.truncate (.ofNat 0) = .natural 0 from rfl,full]

def Puffed (seed : Text) (target k : Nat) (s : Text) :=
  Growth seed target k s ∧ s.length = target ∧ Text.Representable s ∧
  (Number.ofNat s.length).lt (.ofNat target) = false ∧ ∀ h, Cropped h s target

theorem puff {seed : Text} (good : Text.Valid seed) (positive : 0 < seed.length)
    (bound : target ≤ 9007199254740991) (size : seed.length * 2^k = target)
    (exact : ArraySearch.truncate (.ofNat target) = .natural target) :
    Puffed seed target k (copies seed (2^k)) := by
  have len := (copies_length seed (2^k)).trans size
  have room : Text.Representable (copies seed (2^k)) :=
    ⟨copies_valid good _,Nat.le_trans (Nat.le_of_eq len) bound⟩
  refine ⟨growth good positive bound (Nat.le_of_eq size),len,room,?_,fun h => cropped h room len exact⟩
  rw [len,Number.natural_lt_bound _ (Nat.le_trans bound (by decide))]
  exact decide_eq_false (Nat.lt_irrefl _)

end JsProof.Test262.StringReplaceMath
