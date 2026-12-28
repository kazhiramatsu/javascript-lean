import NumberPrecision
import Test262ClassicForCost

/-!
Check actual numeric events in the execution history. Each accepted
operand and result denotes an exact non-negative binary64 value.
Subtraction cannot underflow and division by two must be integral.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForUpdate
open ClassicFor (Action Execution Final Loop skip)
open ForOf (Exit Scalar)
open JsProof.Values (Datum Number)

def fits (n : Nat) := decide (n ≤ 2^53)

def Exact (n : Nat) := (Number.ofNat n).finiteUnits = some (false,n*2^1074)

theorem accurate {n} (ok : fits n = true) : Exact n :=
  Number.natural_exact (of_decide_eq_true ok)

inductive Op where
  | up | down | scale (factor : Nat) | square | half
  deriving Lean.ToExpr, DecidableEq

def Op.right (op : Op) (n : Nat) :=
  match op with
  | .up | .down => 1
  | .scale m => m
  | .square => n
  | .half => 2

def Op.eval (op : Op) (n : Nat) :=
  match op with
  | .up => n+1
  | .down => n-1
  | .scale m => n*m
  | .square => n*n
  | .half => n/2

def Op.guard (op : Op) (n : Nat) :=
  match op with
  | .down => decide (1 ≤ n)
  | .half => decide (n%2 = 0)
  | _ => true

def Op.defined (op : Op) (n : Nat) :=
  fits n && fits (op.right n) && fits (op.eval n) && op.guard n

def Equation (op : Op) (x y result : Nat) : Prop :=
  match op with
  | .up => result = x+y
  | .down => result+y = x
  | .square | .scale _ => result = x*y
  | .half => 0 < y ∧ result*y = x

theorem equation {op : Op} {n} (h : op.guard n = true) :
    Equation op n (op.right n) (op.eval n) := by
  cases op with
  | up | square | scale => rfl
  | down => exact Nat.sub_add_cancel (of_decide_eq_true h)
  | half => exact ⟨Nat.succ_pos _,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (of_decide_eq_true h))⟩

theorem arithmetic {op : Op} {n} (ok : op.defined n = true) :
    Exact n ∧ Exact (op.right n) ∧ Exact (op.eval n) ∧
      Equation op n (op.right n) (op.eval n) := by
  rw [Op.defined,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨accurate ok.1.1.1,accurate ok.1.1.2,accurate ok.1.2,equation ok.2⟩

inductive Relation where
  | lt | gt | eq
  deriving Lean.ToExpr, DecidableEq

def Relation.holds (op : Relation) (x y : Nat) : Prop :=
  match op with
  | .lt => x < y
  | .gt => y < x
  | .eq => x = y

def Relation.test (op : Relation) (x y : Nat) : Bool :=
  match op with
  | .lt => decide (x < y)
  | .gt => decide (y < x)
  | .eq => decide (x = y)

theorem relation (op : Relation) (x y : Nat) :
    op.test x y = true ↔ op.holds (x*2^1074) (y*2^1074) := by
  have pos : 0 < 2^1074 := Nat.pow_pos (by decide)
  cases op with
  | lt | gt =>
    rw [Relation.test,Relation.holds,decide_eq_true_eq]
    exact ⟨fun h => Nat.mul_lt_mul_of_pos_right h pos,
      fun h => Nat.not_le.mp (fun bad => Nat.not_le.mpr h (Nat.mul_le_mul_right _ bad))⟩
  | eq =>
    rw [Relation.test,Relation.holds,decide_eq_true_eq]
    exact ⟨fun h => congrArg (· * 2^1074) h,Nat.eq_of_mul_eq_mul_right pos⟩

inductive Event where
  | arithmetic (op : Op) (value : Nat)
  | compare (op : Relation) (lhs rhs : Nat)
  | closure
  | declaration
  | flag (current : Bool)
  deriving DecidableEq

def Event.allowed : Event → Bool
  | .arithmetic op x => op.defined x
  | .compare _ x y => fits x && fits y
  | _ => true

def Sound : Event → Prop
  | .arithmetic op n =>
    Exact n ∧ Exact (op.right n) ∧ Exact (op.eval n) ∧
      Equation op n (op.right n) (op.eval n)
  | .compare op x y =>
    Exact x ∧ Exact y ∧
      (op.test x y = true ↔ op.holds (x*2^1074) (y*2^1074))
  | _ => True

theorem event_ok {e : Event} (ok : e.allowed = true) : Sound e := by
  cases e with
  | arithmetic => exact arithmetic ok
  | compare op x y =>
    rw [Event.allowed,Bool.and_eq_true] at ok
    exact ⟨accurate ok.1,accurate ok.2,relation _ _ _⟩
  | closure | declaration | flag => trivial

theorem history {es : List Event} (ok : es.all Event.allowed = true) :
    ∀ e ∈ es, Sound e := fun e mem => event_ok ((Values.checked_all _ _).mp ok e mem)

end JsProof.Test262.ClassicForUpdate
