import Test262StringCharLoopCalls

/-! A finite signed loop with a fast proof for identical input strings.
Different strings are compared over the entire requested interval,
including indices outside either string. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCharLoop
open Objects
open Values (Number Text)
open Strings.SingleUnit (read)

variable {x y : Text} {i limit : Int} {n : Nat}

def Exact (i : Int) :=
  (Number.ofInt i).finiteUnits = some (decide (i < 0),i.natAbs * 2^1074)

def Increment (i : Int) :=
  Exact i ∧ Exact 1 ∧ Exact (i+1) ∧
    ∀ scale : Int, (i+1) * scale = i * scale + scale

theorem increment (safe : i.natAbs ≤ 2^53) (next : (i+1).natAbs ≤ 2^53) : Increment i := by
  refine ⟨Number.int_exact safe,Number.int_exact (by decide),Number.int_exact next,?_⟩
  intro scale
  rw [Int.add_mul,Int.one_mul]

inductive Iterations (x y : Text) (limit : Int) : Int → Nat → Prop where
  | done : (Number.ofInt current).lt (.ofInt limit) = false → Iterations x y limit current 0
  | next : (Number.ofInt current).lt (.ofInt limit) = true → Tested x y current →
      Increment current → Iterations x y limit (current+1) rest →
      Iterations x y limit current (rest+1)

def window (x y : Text) (current : Int) : Nat → Bool
  | 0 => true
  | count+1 => decide (read x current = read y current) && window x y (current+1) count

theorem reflexive (s : Text) (i : Int) (n : Nat) : window s s i n = true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [window,decide_eq_true rfl,ih];rfl

theorem window_iff (left : Strings.allowed x = true) (right : Strings.allowed y = true)
    (bound : i.natAbs + n ≤ 2^53) (stop : limit.natAbs ≤ 2^53) (eq : i+n = limit) :
    window x y i n = true ↔ Iterations x y limit i n := by
  induction n generalizing i with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero] at eq
    subst i
    refine ⟨fun _ => .done ?_,fun _ => rfl⟩
    rw [Number.int_lt stop stop,decide_eq_false (Int.lt_irrefl _)]
  | succ n ih =>
    have small : i.natAbs ≤ 2^53 := Nat.le_trans (Nat.le_add_right ..) bound
    have rest : (i+1).natAbs + n ≤ 2^53 := by
      apply Nat.le_trans (Nat.add_le_add_right (Int.natAbs_add_le i 1) n)
      rw [Int.natAbs_one,Nat.add_right_comm]
      exact bound
    have safe := Nat.le_trans (Nat.le_add_right ..) rest
    have tail : i+1+(n:Int) = limit := by
      rw [Int.natCast_succ] at eq
      rw [Int.add_right_comm,Int.add_assoc]
      exact eq
    have earlier : i < limit := by
      rw [← eq]
      exact Int.lt_add_of_pos_right i (Int.natCast_pos.mpr (Nat.zero_lt_succ n))
    rw [window,Bool.and_eq_true,decide_eq_true_eq,← tested_iff left right small safe,ih rest tail]
    constructor
    · exact fun both => .next ((Number.int_lt small stop).trans (decide_eq_true earlier))
        both.1 (increment small safe) both.2
    · intro steps
      cases steps with
      | next _ hit _ rest => exact ⟨hit,rest⟩

structure Program where
  left : Text
  right : Text
  low : Int
  high : Int
  deriving Lean.ToExpr

def Program.count (p : Program) := (p.high-p.low).toNat

abbrev Valid (p : Program) :=
  Strings.allowed p.left = true ∧ Strings.allowed p.right = true ∧ p.low < p.high ∧
  p.low.natAbs + p.count ≤ 2^53 ∧ p.high.natAbs ≤ 2^53 ∧
  (p.left = p.right ∨ p.count ≤ 4096)

def check (p : Program) :=
  decide (Valid p) && (if p.left = p.right then true else window p.left p.right p.low p.count)

def Verified (p : Program) :=
  Valid p ∧ Methods p.left p.right ∧ Iterations p.left p.right p.high p.low p.count

theorem check_iff : check p = true ↔ Verified p := by
  have exactWindow : (if p.left = p.right then true else window p.left p.right p.low p.count)
      = window p.left p.right p.low p.count := by
    split
    next eq => rw [eq,reflexive]
    next => rfl
  rw [check,exactWindow,Bool.and_eq_true,decide_eq_true_eq]
  have ends (ok : Valid p) : p.low+(p.count:Int) = p.high := by
    rw [Program.count,Int.toNat_of_nonneg (Int.sub_nonneg.mpr (Int.le_of_lt ok.2.2.1)),
      Int.add_comm,Int.sub_add_cancel]
  constructor
  · rintro ⟨ok,result⟩
    exact ⟨ok,methods _ _,(window_iff ok.1 ok.2.1 ok.2.2.2.1 ok.2.2.2.2.1 (ends ok)).mp result⟩
  · rintro ⟨ok,_,steps⟩
    exact ⟨ok,(window_iff ok.1 ok.2.1 ok.2.2.2.1 ok.2.2.2.2.1 (ends ok)).mpr steps⟩

theorem verified (ok : check p = true) : Verified p := check_iff.mp ok

end JsProof.Test262.StringCharLoop
