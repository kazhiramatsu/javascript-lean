import Test262TypedArrayIndexKey
import Test262TypedArrayIndexValid
import Test262Reflexivity

/-!
CanonicalNumericIndexString, including signed zero, decimal and
scientific notation. Turning a token into a code is only a proposal.
The actual parse and shortest decimal re-rendering determine the
numeric route. The slot and its absence are checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedImmutableSet
open Values Objects

inductive Code where
  | first | second | ten | minusZero | negative | fraction | large | smallest | largest | infinity | nan
  deriving Repr, DecidableEq, Lean.ToExpr

def Code.units : Code → Text
  | .first => [48]
  | .second => [49]
  | .ten => [49,48]
  | .minusZero => [45,48]
  | .negative => [45,49]
  | .fraction => [49,46,53]
  | .large => [53,57,48,50,57,53,56,49,48,51,53,56,55,48,53,55,48,48,48,48,48]
  | .smallest => [53,101,45,51,50,52]
  | .largest => [49,46,55,57,55,54,57,51,49,51,52,56,54,50,51,49,53,55,101,43,51,48,56]
  | .infinity => [73,110,102,105,110,105,116,121]
  | .nan => [78,97,78]

def Code.key (k : Code) := Key.string k.units

def Code.hit : Code → Option Nat
  | .first => some 0
  | .second => some 1
  | _ => none

def Code.numeric : Code → Option Nat
  | .first => some 0
  | .second => some 1
  | .ten => some 10
  | _ => none

def Code.index (n : Number) : Option Nat :=
  match ByteConversions.integer (.number n) with
  | some (.ofNat i) => if n = .negZero ∨ 3 ≤ i then none else some i
  | _ => none

def Code.accept (k : Code) : Bool :=
  match TypedArrayIndex.route k.key with
  | some (.numeric n) =>
    decide (index n = k.hit ∧ k.key ≠ Assign.indexKey 2 ∧ k.key ≠ Assign.indexKey 3)
  | _ => false

def Code.render (k : Code) :=
  match k.numeric with
  | some i => decide (NumberText.render (.ofNat i) = some k.units)
  | none => true

theorem checked (k : Code) : k.accept = true := by
  cases k <;> kernel_rfl

theorem printed (k : Code) : k.render = true := by
  cases k <;> kernel_rfl

theorem Code.classified (k : Code) :
    ∃ n, TypedArrayIndex.Classified k.key (.numeric n) ∧ Code.index n = k.hit ∧
      k.key ≠ Assign.indexKey 2 ∧ k.key ≠ Assign.indexKey 3 := by
  have pass := checked k
  unfold accept at pass
  cases route : TypedArrayIndex.route k.key with
  | none => rw [route] at pass;cases pass
  | some kind =>
    cases kind with
    | ordinary => rw [route] at pass;cases pass
    | numeric n =>
      rw [route] at pass
      exact ⟨n,TypedArrayIndex.classified_iff.mp route,of_decide_eq_true pass⟩

theorem Code.printed {k : Code} (ok : k.numeric = some i) :
    NumberText.render (.ofNat i) = some k.units := by
  have h := TypedImmutableSet.printed k
  rw [render,ok] at h
  exact of_decide_eq_true h

end JsProof.Test262.TypedImmutableSet
