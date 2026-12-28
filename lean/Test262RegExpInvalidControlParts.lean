import Test262RegExpInvalidControlSchedule

/-! Bound each kernel replay by splitting the pure scan, keeping
all original arithmetic, constructor, filter and final checks.
The proof for the concatenated list recovers the ordinary check.
An overlong list must still verify the entire remaining suffix. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpInvalidControl.Parts

inductive Block where
  | guard (yes : Bool)
  | interval (q : Choice) (first count : Nat)
  | empty

def eval (a : Body) : Block → Bool
  | .guard yes => yes
  | .interval q n k => scan a q n k
  | .empty => row a none

def tests (a : Body) : List Block → Bool
  | [] => true
  | b :: bs => eval a b && tests a bs

theorem tests_append (a : Body) (xs ys : List Block) :
    tests a (xs ++ ys) = (tests a xs && tests a ys) := by
  induction xs with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append,tests,tests,ih,Bool.and_assoc]

def divide (q : Choice) (n k : Nat) : Nat → List Block
  | 0 => [.interval q n k]
  | m+1 =>
    if 8 < k then .interval q n 8 :: divide q (n+8) (k-8) m
    else [.interval q n k]

theorem interval (a : Body) (q : Choice) (n k m : Nat) :
    tests a (divide q n k m) = scan a q n k := by
  induction m generalizing n k with
  | zero => rw [divide,tests,tests,Bool.and_true];rfl
  | succ m ih =>
    rw [divide]
    split
    next more =>
      rw [tests,ih,eval,← split_scan,Nat.add_sub_of_le (Nat.le_of_lt more)]
    next => rw [tests,tests,Bool.and_true];rfl

def span (q : Choice) (w : Range) :=
  if w.lo ≤ w.hi ∧ w.hi < 65536 then divide q w.lo (w.hi+1-w.lo) 32
  else [.guard false]

theorem ranged (a : Body) (q : Choice) (w : Range) :
    tests a (span q w) = test a q w := by
  rw [span,test]
  split
  next ok => rw [interval,decide_eq_true ok];rfl
  next no => rw [decide_eq_false no];rfl

def before : List Range → List Block
  | [] => []
  | w :: ws => span none w ++ before ws

theorem plain_ranges (a : Body) (ws : List Range) : tests a (before ws) = plain a ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [before,tests_append,ranged,ih,plain]

def plan (x : Program) : List Block :=
  match compile x.filter with
  | none => [.guard false]
  | some p =>
    .guard (decide (0 < x.body.divisor ∧ x.body.divisor ≤ 65536)) ::
      ((before x.before ++ span (some (x.filter,p)) x.range) ++ [.empty])

theorem exact_plan (x : Program) : tests x.body (plan x) = check x := by
  unfold plan check
  cases compile x.filter with
  | none => rfl
  | some p =>
    dsimp only
    rw [tests,tests_append,tests_append,plain_ranges,ranged,tests,tests,
      Bool.and_true,Bool.and_assoc,Bool.and_assoc,Bool.and_assoc]
    rfl

def block (x : Program) (n : Nat) :=
  match (plan x).drop n with
  | [] => true
  | b :: _ => eval x.body b

def remaining (x : Program) (n : Nat) := tests x.body ((plan x).drop n)

theorem step (h : block x n = true) (rest : remaining x (n+1) = true) :
    remaining x n = true := by
  unfold remaining at rest ⊢
  unfold block at h
  rw [← List.drop_drop] at rest
  generalize (plan x).drop n = xs at h rest ⊢
  cases xs with
  | nil => rfl
  | cons b bs => exact Bool.and_eq_true_iff.mpr ⟨h,rest⟩

theorem checked (ok : remaining x 0 = true) : check x = true := by
  rw [← exact_plan]
  exact ok

end JsProof.Test262.RegExpInvalidControl.Parts
