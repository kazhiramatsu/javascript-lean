import Test262JumpLetTrace
import Test262JumpCatchBody

/-!
The bounded y loop has its own lexical name and site history. A continue to outer bypasses the final copy and test. Other exits reach the test a third time.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLet
open GeneratorMeta (V num flag strict truth)
open TryFlow (Result)
open Values (Number)

inductive Nested where
  | within
  | after
  | outward
  deriving Lean.ToExpr

def Nested.labels : Nested → List String
  | .outward => ["outer"]
  | _ => []

/-- Both operands of == are Numbers, so IsLooselyEqual delegates to
IsStrictlyEqual. No object conversion or string comparison occurs. -/
theorem numeric {y : Nat} (small : y ≤ 2^53) :
    strict (num y) (num 2) = decide (y = 2) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact JumpCatch.equal_iff small (by decide)

def branch : Action :=
  TryFlow.condition .undef truth
    (fun s => some (.ok (flag (strict (num s.index) (num 2))),s))
    (fun s => some (.next (some "outer") none,s)) TryFlow.empty

def inside (op : Nested) : Action := fun s =>
  let t := s.bump 1
  match op with
  | .within => some (.next none (some (num s.total)),t)
  | .after => some (.normal (some (num s.total)),t)
  | .outward => branch t

def inner (op : Nested) := machine 2 [] (inside op)

def innerResult (op : Nested) (n : Nat) : TryFlow.Outcome Frame V :=
  let y := (initial n).next 1
  match op with
  | .within | .after => (.normal (some (num (n+1))),y.next 1)
  | .outward => (.next (some "outer") (some .undef),y.bump 1)

def ticks : Nested → Nat
  | .outward => 2
  | _ => 3

theorem enters {s : Frame} (ok : s.index < 2) {op} :
    (inner op).condition true s = some true := by
  change some ((Number.ofNat s.index).lt (Number.ofNat 2)) = _
  have small : 2 ≤ 2^53 := by decide
  rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt ok) small) small,decide_eq_true ok]

theorem stopped {s : Frame} (ok : s.index = 2) {op} :
    (inner op).condition true s = some false := by
  change some ((Number.ofNat s.index).lt (Number.ofNat 2)) = _
  have small : 2 ≤ 2^53 := by decide
  rw [ok,Number.natural_lt small small,decide_eq_false (Nat.lt_irrefl 2)]

theorem outward (s : Frame) (ok : s.index < 2) :
    inside .outward s = some
      (if s.index+1 = 2 then .next (some "outer") (some .undef) else .normal (some .undef),
       s.bump 1) := by
  have small : (s.bump 1).index ≤ 2^53 :=
    Nat.le_trans (show s.index+1 ≤ 2 from ok) (by decide)
  unfold inside branch TryFlow.condition
  dsimp only
  rw [numeric small]
  change _ = some (if (s.bump 1).index = 2 then _ else _,_)
  by_cases h : (s.bump 1).index = 2
  · rw [decide_eq_true h,ite_eq_left h];rfl
  · rw [decide_eq_false h,ite_eq_right h];rfl

theorem inner_trace (op : Nested) (n : Nat) :
    TryLoop.Trace (inner op) (ticks op) true .undef (initial n) (innerResult op n) := by
  let a := initial n
  let b := a.next 1
  let c := b.next 1
  have ca : a.index < 2 := Nat.zero_lt_succ 1
  have cb : b.index < 2 := Nat.lt_succ_self 1
  cases op with
  | within =>
    refine .more (x := num n) (t := b)
      (.more (e := .next none (some (num n))) (t := a.bump 1) (enters ca) rfl rfl rfl) ?_
    refine .more (x := num (n+1)) (t := c)
      (.more (e := .next none (some (num (n+1)))) (t := b.bump 1) (enters cb) rfl rfl rfl) ?_
    exact .done (.stopped (stopped rfl))
  | after =>
    refine .more (x := num n) (t := b)
      (.more (e := .normal (some (num n))) (t := a.bump 1) (enters ca) rfl rfl rfl) ?_
    refine .more (x := num (n+1)) (t := c)
      (.more (e := .normal (some (num (n+1)))) (t := b.bump 1) (enters cb) rfl rfl rfl) ?_
    exact .done (.stopped (stopped rfl))
  | outward =>
    have ha := TryLoop.routed (ls := []) (outward a ca)
    have hb := TryLoop.routed (ls := []) (outward b cb)
    rw [ite_eq_right (show a.index+1 ≠ 2 from Nat.ne_of_lt cb)] at ha
    rw [ite_eq_left (show b.index+1 = 2 from rfl)] at hb
    refine .more (x := .undef) (t := b)
      (.more (enters ca) ha rfl rfl) ?_
    exact .done (.exit (m := inner .outward) (enters cb) hb rfl)

theorem local_count (op : Nested) (n : Nat) :
    (innerResult op n).2.total = n+2 ∧
    (innerResult op n).2.index = 2 ∧
    (innerResult op n).2.history.locals.length = ticks op ∧
    (innerResult op n).2.cell.leave = some .referenceError := by
  cases op <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.JumpLet
