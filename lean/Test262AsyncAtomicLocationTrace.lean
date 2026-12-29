import Test262AsyncAtomicLocationMemory
import Test262AsyncAtomicLocationService

/-!
Construct both full registration orders and three interleavings with one delayed waiter. Each projection has the exact parent reads, notifications and report requests of its branch. The two child increments always precede their own waits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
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
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

/-- Acknowledged sequential broadcasts, late worker at either slot,
or a registration that occurs during the first report wait. -/
inductive Control where
  | full (first : Agent) | stopB | stopA | justInTime
  deriving DecidableEq, Repr

def Control.plan : Control → Plan
  | .full x => ⟨x,true,.beforeB⟩
  | .stopB => ⟨.a,false,.beforeB⟩
  | .stopA => ⟨.b,true,.late⟩
  | .justInTime => ⟨.b,true,.between⟩

def Control.first (c : Control) := c.plan.order

inductive Action where
  | increment (x : Agent)
  | wait (x : Agent)
  | load
  | notify (i : Nat)
  | read (x : Agent)
  deriving DecidableEq, Repr

def Control.steps (c : Control) : List Action :=
  .increment c.first :: .wait c.first :: .increment c.first.other ::
  match c with
  | .full _ => [.wait c.first.other,.load,.load,.notify 1,.notify 3,.notify 2,.read .b,
    .notify 0,.read .a]
  | .stopB => [.load,.load,.notify 1,.notify 3,.notify 2,.wait .b]
  | .stopA => [.load,.load,.notify 1,.notify 3,.notify 2,.read .b,.notify 0,.wait .a]
  | .justInTime => [.load,.load,.notify 1,.notify 3,.notify 2,.wait .a,.read .b,
    .notify 0,.read .a]

def Action.agent : Action → Option Agent
  | .increment x | .wait x => some x
  | _ => none

def localSteps (owner : Option Agent) (steps : List Action) :=
  steps.filter (fun x => decide (x.agent = owner))

def Branch.actions : Branch → List Action
  | .missB => [.load,.load,.notify 1,.notify 3,.notify 2]
  | .missA => [.load,.load,.notify 1,.notify 3,.notify 2,.read .b,.notify 0]
  | .passed => [.load,.load,.notify 1,.notify 3,.notify 2,.read .b,.notify 0,.read .a]

theorem owner (c : Control) (x : Agent) :
    localSteps (some x) c.steps = [.increment x,.wait x] := by
  cases c with
  | full first => cases first <;> cases x <;> rfl
  | _ => cases x <;> rfl

theorem caller (c : Control) : localSteps none c.steps = c.plan.branch.actions := by
  cases c <;> rfl

def project (v : View) : Bool → List Action → List Entry
  | _,[] => []
  | seen,.increment _::xs =>
    .inr (if seen then second v else AtomicAgent.mark v) :: project v true xs
  | seen,.load::xs => .inr (inspected v.layout 2) :: project v seen xs
  | seen,.wait x::xs => .inl x :: project v seen xs
  | seen,_::xs => project v seen xs

theorem woven (v : View) (c : Control) :
    Weave [c.first,c.first.other] (counters v 0 0) (project v false c.steps) := by
  cases c with
  | full => exact .load (.enter (.load (.enter (.load (.load .nil)))))
  | _ => exact .load (.enter (.load (.load (.load (.enter .nil)))))

theorem logged (v : View) (little : Bool) (c : Control) :
    ∃ t, Together v little (project v false c.steps) zeros t ∧
      zeroReads v little t ∧ (count v little).read t = 2 :=
  physical v little (woven v c)

end JsProof.Test262.AsyncAtomicLocation
