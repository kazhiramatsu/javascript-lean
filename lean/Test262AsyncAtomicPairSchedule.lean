import Test262AsyncAtomicPairMemory

/-!
For each possible registration cut construct a sequentially consistent witness. Both increments precede both successful polls. Every worker still increments before reading and enqueuing in its own waitAsync call. The later cleanup belongs to the observer alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPair
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First applySchedule clear pending sent notify Cut)

open AsyncAtomicRace (enroll enrolled)
open AtomicAgent (Merge Together)

inductive Action where
  | add (x : Agent)
  | loaded
  | enter (x : Agent)
  | notify
  deriving DecidableEq, Repr

def central (firstAdd x : Agent) (lag : Lag) : List Action :=
  .add firstAdd :: .add firstAdd.other ::
    match lag with
    | .neither => [.enter x,.enter x.other,.loaded,.loaded,.notify]
    | .second => [.enter x,.loaded,.loaded,.notify,.enter x.other]
    | .both => [.loaded,.loaded,.notify,.enter x,.enter x.other]

def Action.owner : Action → Option Agent
  | .add x | .enter x => some x
  | _ => none

def localSteps (o : Option Agent) (steps : List Action) :=
  steps.filter (fun step => decide (step.owner = o))

theorem process (firstAdd x y : Agent) (lag : Lag) :
    localSteps (some y) (central firstAdd x lag) = [.add y,.enter y] := by
  cases firstAdd <;> cases x <;> cases y <;> cases lag <;> rfl

theorem helper (firstAdd x : Agent) (lag : Lag) :
    localSteps none (central firstAdd x lag) = [.loaded,.loaded,.notify] := by
  cases lag <;> rfl

def project (v : View) : Bool → List Action → List (Sum Record Record)
  | _,[] => []
  | seen,.add _::xs =>
    .inr (if seen then second v else AtomicAgent.mark v) :: project v true xs
  | seen,.loaded::xs => .inr (inspected v.layout 2) :: project v seen xs
  | seen,.enter _::xs => .inl (inspected v.layout 0) :: project v seen xs
  | seen,.notify::xs => project v seen xs

theorem merged (v : View) (firstAdd x : Agent) (lag : Lag) :
    Merge (loads v) (counters v 0 0) (project v false (central firstAdd x lag)) := by
  cases lag with
  | neither => exact .counter (.counter (.data (.data (.counter (.counter .nil)))))
  | second => exact .counter (.counter (.data (.counter (.counter (.data .nil)))))
  | both => exact .counter (.counter (.counter (.counter (.data (.data .nil)))))

theorem realistic (v : View) (little : Bool) (firstAdd x : Agent) (lag : Lag) :
    ∃ t, Together v.format (v.data little) (v.counter little)
        (project v false (central firstAdd x lag)) zeros t ∧
      (v.data little).read t = 0 ∧ (v.counter little).read t = 2 :=
  physical v little (merged v firstAdd x lag)

def split : List Action → Bool → List Nat × List Nat
  | [],_ => ([],[])
  | .notify::xs,_ => split xs true
  | .enter x::xs,late =>
    let (pre,post) := split xs late
    if late then (pre,x.id::post) else (x.id::pre,post)
  | _::xs,late => split xs late

theorem partition (firstAdd x : Agent) (lag : Lag) :
    split (central firstAdd x lag) false = (before x lag,after x lag) := by
  cases lag <;> rfl

def issued (trace : List Action) :=
  let (pre,post) := split trace false
  notify 0 0 (.finite 2) pre post clear

theorem issued_eq (firstAdd x : Agent) (lag : Lag) :
    issued (central firstAdd x lag) = wake x lag := by
  rw [issued,partition]
  rfl

theorem enroll_pair (key a b : Nat) (s : AtomicNotify.State S) (k : Nat) :
    (enroll key [a,b] s).waiting k =
    (AsyncAtomicNotify.add b key 1 (AsyncAtomicNotify.add a key 1 s)).waiting k := by
  change _ = (enroll key [b] (enroll key [a] s)).waiting k
  by_cases eq : k = key
  · subst k
    rw [(enrolled ..).1,(enrolled ..).1,(enrolled ..).1,List.append_assoc]
    rfl
  · rw [(enrolled ..).2.1 k eq,(enrolled ..).2.1 k eq,(enrolled ..).2.1 k eq]

/-- A separate, post-test cleanup notify can release only the missed waiters. -/
theorem recovery (x : Agent) (lag : Lag) :
    let missed := AtomicNotify.notify 0 0 .unlimited (wake x lag).2
    (wake x lag).1 + missed.1 = 2 ∧ missed.2.waiting 0 = [] ∧
      missed.2.events = [sent x.id,sent x.other.id] := by
  cases x <;> cases lag <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncAtomicPair
