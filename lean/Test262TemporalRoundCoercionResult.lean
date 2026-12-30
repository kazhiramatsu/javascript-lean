import Test262TemporalCoercionAnswer
import Test262TemporalStepRoundInput

/-!
Compute both successful rounding results from the quantity after ToNumber. Five abrupt cases follow from ToNumber and GetRoundingIncrementOption, before the mode or unit is read.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Enters MemberLookup)
open TemporalPrecision (Seen Bag)
open TemporalStepRound (Expected Matches matchesResult matched)
open TemporalRound (Point Held Created)
open TemporalCoercion (Context Provided Numeric InputCase casesInOrder Stopped)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalRoundUnits (Added)
open GeneratorMeta (V ascii key)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u v z : World S}
  {i j k fn : ObjectId} {p : Point} {y : Payload} {c : InputCase}
  {strict : Bool} {x : V}

structure Answers where
  unit : Text
  yes : Expected
  observed : Expected
  deriving Lean.ToExpr

def fields (a : Answers) (n : Nat) : StepRound.Fields :=
  ⟨a.unit,some (.ofNat n),none⟩

def matchesFor (p : Point) (a : Answers) (n : Nat) (expected : Expected) :=
  (StepRound.calculate (fields a n) p.offset p.payload).any (fun y => matchesResult y expected)

def checkBoth (p : Point) (a : Answers) :=
  matchesFor p a 1 a.yes && matchesFor p a 2 a.observed

variable {a : Answers}

inductive Respond (p : Point) (a : Answers) : InputCase → Except Fault Payload → Prop where
  | stopped {c : InputCase} {f : Fault} : Stopped c.number f → Respond p a c (.error f)
  | yes {y : Payload} : InputCase.yes.number = .normal (.ofNat 1) →
      StepRound.Result (fields a 1) p.offset p.payload y → Matches y a.yes →
      Respond p a .yes (.ok y)
  | observer {y : Payload} : InputCase.observer.number = .normal (.ofNat 2) →
      StepRound.Result (fields a 2) p.offset p.payload y → Matches y a.observed →
      Respond p a .observer (.ok y)

theorem computed {n target} (ok : matchesFor p a n target = true) :
    ∃ y, StepRound.Result (fields a n) p.offset p.payload y ∧ Matches y target := by
  unfold matchesFor at ok
  cases eq : StepRound.calculate (fields a n) p.offset p.payload with
  | none => rw [eq] at ok; cases ok
  | some y =>
    rw [eq] at ok
    exact ⟨y,StepRound.calculated eq,matched ok⟩

theorem respond (ok : checkBoth p a = true) (c : InputCase) :
    ∃ out, Respond p a c out := by
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
  cases c with
  | nil | no | empty => exact ⟨_,.stopped (.range (Increment.read_iff.mp rfl))⟩
  | big | symbol => exact ⟨_,.stopped .type⟩
  | yes =>
    obtain ⟨_,value,read⟩ := computed one
    exact ⟨_,.yes rfl value read⟩
  | observer =>
    obtain ⟨_,value,read⟩ := computed two
    exact ⟨_,.observer rfl value read⟩

theorem valid {a} (ok : Respond p a c (.ok y)) : y.valid = true := by
  cases ok with
  | yes _ proof _ | observer _ proof _ => exact proof.valid

end JsProof.Test262.TemporalRoundCoercion
