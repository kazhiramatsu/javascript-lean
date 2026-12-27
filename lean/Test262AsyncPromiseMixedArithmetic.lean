import Test262AsyncPromiseMixedSyntax
import NumberPrecision

/-!
Specialize the numeric operators after checking the delivered JS value. All three binary64 data values must encode the exact represented natural numbers. A string, a missing argument or a potentially inexact result cannot pass this arithmetic path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open Values (Number)
open Async (Outcome)
open AsyncPromiseIter (guardSome)

def Arithmetic.apply (x y : Nat) : Arithmetic → Nat
  | .plus => x+y
  | .times => x*y

def Seed.natural : Seed → Option Nat
  | .immediate _ (.number n) | .executor (.number n) | .nested (.number n) => some n
  | _ => none

def compute (op : Arithmetic) (x y : Nat) (v : Async.Value) : Option Number := do
  guard (v.same (PromiseMethod.number x))
  guard (decide (x ≤ 2^53) && decide (y ≤ 2^53) && decide (op.apply x y ≤ 2^53))
  return Number.ofNat (op.apply x y)

def Units (v : Number) (n : Nat) : Prop :=
  v.finiteUnits = some (false,n*2^1074)

theorem exact_arithmetic {v : Async.Value} {op : Arithmetic} {x y : Nat} {result : Number}
    (ok : compute op x y v = some result) :
    (∃ n, v = .scalar (.number n) ∧ Units n x) ∧
    Units (Number.ofNat y) y ∧ Units result (op.apply x y) := by
  unfold compute at ok
  obtain ⟨eq,ok⟩ := guardSome ok
  obtain ⟨bounds,ok⟩ := guardSome ok
  cases ok
  obtain ⟨xy,z⟩ := Bool.and_eq_true_iff.mp bounds
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp xy
  exact ⟨⟨Number.ofNat x,(Async.Value.same_iff _ _).mp eq,
      Number.natural_exact (of_decide_eq_true a)⟩,
    Number.natural_exact (of_decide_eq_true b),
    Number.natural_exact (of_decide_eq_true z)⟩

theorem sum {v : Async.Value} {x y : Nat} {n : Number}
    (ok : compute .plus x y v = some n) : Units n (x+y) := (exact_arithmetic ok).2.2

theorem product {v : Async.Value} {x y : Nat} {n : Number}
    (ok : compute .times x y v = some n) : Units n (x*y) := (exact_arithmetic ok).2.2

def expression (seed : Seed) (v : Async.Value) : Operand → Option PromiseMethod.Expr
  | .literal x => some (.literal x.value)
  | .argument => some .argument
  | .arithmetic op rhs => do
    let n ← seed.natural
    let answer ← compute op n rhs v
    return .literal (.number answer)

theorem arithmetic_operand {seed : Seed} {op : Arithmetic} {rhs : Nat} {v : Async.Value}
    {expr : PromiseMethod.Expr} (ok : expression seed v (.arithmetic op rhs) = some expr) :
    ∃ x n, seed.natural = some x ∧ v = PromiseMethod.number x ∧
      expr = .literal (.number n) ∧ Units n (op.apply x rhs) := by
  rw [expression] at ok
  obtain ⟨x,origin,ok⟩ := Async.bind_some ok
  obtain ⟨n,step,ok⟩ := Async.bind_some ok
  cases ok
  have eq := step
  unfold compute at eq
  obtain ⟨same,_⟩ := guardSome eq
  exact ⟨x,n,origin,(Async.Value.same_iff _ _).mp same,rfl,(exact_arithmetic step).2.2⟩

end JsProof.Test262.AsyncPromiseMixed
