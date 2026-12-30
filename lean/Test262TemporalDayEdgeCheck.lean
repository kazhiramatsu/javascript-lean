import Test262TemporalDayEdgeRead
import Test262TemporalRoundGuardArguments

/-!
A throwing assertion must be reached with a valid initialized receiver and fully decoded arguments. The positive startOfDay case additionally checks equality of the resulting instant.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag)
open GeneratorMeta (key V)
open TemporalRoundGuard (config)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Seen)
open RoundGuard (Settings Inspected decideBag)
variable {S : Type} {w u v t z : World S} {i j fn : ObjectId} {r : Realm}
  {p : Local} {x : Receiver} {b : Bag} {opts : Option Bag} {a : Action} {q : Row}

def round (p : Local) (b : Bag) : Bool :=
  match config b with
  | some f =>
    match decideBag .zonedDateTime f with
    | .ready s => roundFails s p
    | .reject _ => false
  | none => false

structure Rounded (p : Local) (b : Bag) : Prop where
  inspected : ∃ f s, config b = some f ∧
    Inspected .zonedDateTime f (.ready s) ∧ RoundFailure s p

theorem rounded (ok : round p b = true) : Rounded p b := by
  unfold round at ok
  cases c : config b with
  | none => rw [c] at ok; cases ok
  | some f =>
    rw [c] at ok
    change (match decideBag .zonedDateTime f with
      | .ready s => roundFails s p
      | .reject _ => false) = true at ok
    have h := RoundGuard.inspected .zonedDateTime f
    cases d : decideBag .zonedDateTime f with
    | reject => rw [d] at ok; cases ok
    | ready s =>
      rw [d] at ok h
      exact ⟨f,s,c,h,roundFailure ok⟩

def checkAction (x : Receiver) (p : Local) (opts : Option Bag) : Action → Bool
  | .hours => twoDays p
  | .start false => !(usable p.start)
  | .start true => usable p.start && decide (p.start = x.epoch)
  | .setTime arg => withTime p arg
  | .round => opts.any (round p)

inductive OutcomeOf (x : Receiver) (p : Local) (opts : Option Bag) : Action → Prop
  | hours : FailedDay p → OutcomeOf x p opts .hours
  | start : Outside p.start → OutcomeOf x p opts (.start false)
  | same : InRange p.start → p.start = x.epoch → OutcomeOf x p opts (.start true)
  | setTime {arg} : TimeFailure p arg → OutcomeOf x p opts (.setTime arg)
  | round {b : Bag} : opts = some b → Rounded p b → OutcomeOf x p opts .round

theorem result (ok : checkAction x p opts a = true) : OutcomeOf x p opts a := by
  cases a with
  | hours => exact .hours (failedDay ok)
  | start same =>
    cases same with
    | false =>
      rw [checkAction,Bool.not_eq_true'] at ok
      exact .start (rejected ok)
    | true =>
      rw [checkAction,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .same (accepted ok.1) ok.2
  | setTime => exact .setTime (timeFailure ok)
  | round =>
    cases opts with
    | none => cases ok
    | some b => exact .round rfl (rounded ok)

def checkRow (opts : Option Bag) (q : Row) :=
  (locate q.receiver).any fun p => checkAction q.receiver p opts q.action

structure Valid (opts : Option Bag) (q : Row) : Prop where
  value : Evaluates q.ns q.receiver.epoch
  computation : ∃ p, Located q.receiver p ∧ OutcomeOf q.receiver p opts q.action

theorem valid (ok : checkRow opts q = true) : Valid opts q := by
  unfold checkRow at ok
  cases c : locate q.receiver with
  | none => rw [c] at ok; cases ok
  | some p =>
    rw [c] at ok
    exact ⟨evaluated _,p,located c,result ok⟩

def checkRows (g : Program) :=
  !g.rows.isEmpty && g.options.all Bag.supplied && g.rows.all (checkRow g.options)

end JsProof.Test262.TemporalDayEdge
