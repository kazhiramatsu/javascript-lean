import Test262TemporalShiftErrorOptions

/-!
Check method availability, convert both constructors and identify the exact arithmetic exception for each call. A second declaration must construct an instance of the same family.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}

def test (x : Input) (trial : Trial) (reject : Bool) : Bool :=
  (site x.family trial.sub).target.admitted &&
    match x.evaluate,trial.input.evaluate with
    | some v,some (.duration d) => fails trial.sub reject d v
    | _,_ => false

structure Condition (x : Input) (trial : Trial) (reject : Bool) : Prop where
  method : (site x.family trial.sub).target.Listed
  inputs : ∃ v d, x.evaluate = some v ∧ trial.input.evaluate = some (.duration d) ∧
    Fails trial.sub reject d v

theorem condition (ok : test x trial reject = true) : Condition x trial reject := by
  rw [test,Bool.and_eq_true] at ok
  refine ⟨TemporalBuiltin.listed ok.1,?_⟩
  have hit := ok.2
  split at hit
  · exact ⟨_,_,by assumption,by assumption,failed hit⟩
  · cases hit

def second (x : Input) (reject : Bool) : Next → Bool
  | .endBlock => true
  | .reuse trial => test x trial reject
  | .bind y trial => decide (x.family = y.family) && test y trial reject

inductive Later (x : Input) (reject : Bool) : Next → Prop where
  | done : Later x reject .endBlock
  | reuse {trial : Trial} : Condition x trial reject → Later x reject (.reuse trial)
  | bind {y : Input} {trial : Trial} : x.family = y.family → Condition y trial reject →
      Later x reject (.bind y trial)

theorem later {next : Next} (ok : second x reject next = true) : Later x reject next := by
  cases next with
  | endBlock => exact .done
  | reuse => exact .reuse (condition ok)
  | bind =>
    rw [second,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .bind ok.1 (condition ok.2)

def admitted (f : Family) : Bool :=
  decide (f = .date ∨ f = .dateTime ∨ f = .yearMonth ∨ f = .zonedDateTime)

def check (p : Program) : Bool :=
  admitted p.first.family &&
    match policy p with
    | none => false
    | some reject => test p.first p.trial reject && second p.first reject p.rest

theorem accepted (ok : check p = true) :
    admitted p.first.family = true ∧ ∃ reject, Policy p reject ∧
      Condition p.first p.trial reject ∧ Later p.first reject p.rest := by
  rw [check,Bool.and_eq_true] at ok
  have hit := ok.2
  split at hit
  · cases hit
  · rw [Bool.and_eq_true] at hit
    exact ⟨ok.1,_,selected (by assumption),condition hit.1,later hit.2⟩

end JsProof.Test262.TemporalShiftError
