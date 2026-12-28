import Test262TrySwitchDispatch
import Test262TryLoopSemantics
import Test262GeneratorMetaEval

/-!
Strict equality runs after evaluating the case expression. Native function objects occupy identities 0 and 1. Boxed numbers have fresh identities and retain their NumberData values. An isNaN call can affect selection only for Boolean discriminants, independent of the exact stringification of native functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchMatch
open Values (Datum Number)
open GeneratorMeta (strict)
abbrev V := Objects.Value

def numeric (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n))

def booleanNumber : Bool → V
  | true => numeric 1
  | false => numeric 0

theorem boolean_zero : booleanNumber false = .primitive (.number Number.posZero) := rfl

theorem object_eq (i j : Nat) :
    strict (.object i) (.object j) = true ↔ i = j :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem nan_misses (x : V) : strict (.primitive (.number .nan)) x = false := by
  cases x with
  | primitive d => cases d <;> rfl
  | _ => rfl

theorem zero_sign :
    strict (.primitive (.number Number.negZero)) (.primitive (.number Number.posZero)) = true :=
  rfl

def flagMatch : V → Bool
  | .primitive (.flag b) => !b
  | _ => false

-- The host intrinsic is unmodified. Its result is a Boolean and both
-- Boolean inputs coerce to a finite number. No assumption about the
-- spelling of Function.prototype.toString is used for function inputs.
def Answer (x : V) (b : Bool) : Prop :=
  ∀ t, x = .primitive (.flag t) → b = false

theorem flag_iff (x : V) (b : Bool) (ok : Answer x b) :
    strict x (.primitive (.flag b)) = flagMatch x := by
  cases x with
  | primitive d =>
    cases d with
    | flag t =>
      rw [ok t rfl]
      cases t <;> rfl
    | _ => rfl
  | _ => rfl

structure State where
  cells : TryLoop.Store := {}
  boxes : List Nat := []
  calls : List V := []
  x : Option Nat := none
  n : Option V := none

def State.fresh (s : State) := s.boxes.length + 2

def State.alloc (s : State) (n : Nat) : V × State :=
  (.object s.fresh,{s with boxes := n::s.boxes})

theorem new_identity (s : State) (n k : Nat) (old : k < s.fresh) :
    strict (.object k) (s.alloc n).1 = false ∧
    (s.alloc n).2.fresh = s.fresh+1 ∧ (s.alloc n).2.boxes = n::s.boxes := by
  exact ⟨decide_eq_false (Nat.ne_of_lt old),rfl,rfl⟩

theorem different_boxes (s : State) (m n : Nat) :
    strict (s.alloc m).1 ((s.alloc m).2.alloc n).1 = false :=
  (new_identity (s.alloc m).2 n s.fresh (Nat.lt_succ_self _)).1

def initial (box : Option Nat) (coerce : Option Bool) : State :=
  let start : State := { n := coerce.map booleanNumber }
  match box with
  | none => start
  | some n => { (start.alloc n).2 with x := some start.fresh }

inductive Term where
  | literal (d : Datum)
  | x | n | parseIntFn | isNaNFn
  | sum (a b : Nat)
  deriving Lean.ToExpr

def Term.eval (s : State) : Term → Option V
  | .literal d => some (.primitive d)
  | .x => s.x.map Objects.Value.object
  | .n => s.n
  | .parseIntFn => some (.object 0)
  | .isNaNFn => some (.object 1)
  | .sum a b => if a+b ≤ 2^53 then some (numeric (a+b)) else none

theorem sum_exact {s a b v} (ok : Term.eval s (.sum a b) = some v) :
    v = numeric (a+b) ∧ TryLoop.Accurate (.ofNat a) ∧ TryLoop.Accurate (.ofNat b) ∧
    TryLoop.Accurate (.ofNat (a+b)) := by
  rw [Term.eval] at ok
  split at ok
  · rename_i h
    exact ⟨(Option.some.inj ok).symm,Number.int_exact (Nat.le_trans (Nat.le_add_right ..) h),
      Number.int_exact (Nat.le_trans (Nat.le_add_left ..) h),Number.int_exact h⟩
  · cases ok

inductive Key where
  | term (a : Term)
  | box (n : Nat)
  | isNaN
  deriving Lean.ToExpr

def selector (input : V) : CaseBlock.Selector State Key TryLoop.Value
  | .term a,s => do pure (.ok (strict input (← a.eval s)),s)
  | .box n,s =>
    let (value,t) := s.alloc n
    some (.ok (strict input value),t)
  | .isNaN,s => some (.ok (flagMatch input),{s with calls := input::s.calls})

theorem predicate_selected {x b} (answer : Answer x b) (s : State) :
    selector x .isNaN s = some (.ok (strict x (.primitive (.flag b))),
      {s with calls := x::s.calls}) := by rw [flag_iff _ _ answer];rfl

end JsProof.Test262.SwitchMatch
