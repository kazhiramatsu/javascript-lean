import Test262AsyncAtomicLocationTrace

/-!
Check the same interleaving against the location-indexed notification engine. Record the dispatch history seen by each poll and each still-pending worker. The control which delays A only until B's report still passes.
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

structure Tape where
  counts : List Nat
  reports : List (Agent × List Effect)
  state : Queue

def collect (v : View) : List Action → Queue → Tape
  | [],s => ⟨[],[],s⟩
  | (.wait x)::more,s => collect v more (enroll v x s)
  | (.read x)::more,s =>
    let t := collect v more s
    {t with reports := (x,s.events)::t.reports}
  | (.notify i)::more,s =>
    let (n,next) := ring v i s
    let t := collect v more next
    {t with counts := n::t.counts}
  | _::more,s => collect v more s

def Branch.counts : Branch → List Nat
  | .missB => [0,0,0]
  | .missA => [0,0,1,0]
  | .passed => [0,0,1,1]

def Branch.reports : Branch → List (Agent × List Effect)
  | .missB => []
  | .missA => [(.b,[sent 2])]
  | .passed => [(.b,[sent 2]),(.a,[sent 2,sent 1])]

def Branch.events : Branch → List Effect
  | .missB => []
  | .missA => [sent 2]
  | .passed => [sent 2,sent 1]

def record (v : View) (c : Control) := collect v c.steps clear

theorem counted (v : View) (c : Control) :
    (record v c).counts = c.plan.branch.counts := by
  cases c with
  | full first => cases first <;> cases v <;> rfl
  | _ => cases v <;> rfl

theorem requested (v : View) (c : Control) :
    (record v c).reports = c.plan.branch.reports := by
  cases c with
  | full first => cases first <;> cases v <;> rfl
  | _ => cases v <;> rfl

theorem requests (v : View) (c : Control) :
    (record v c).reports.length = c.plan.branch.reads := by
  rw [requested]
  cases c <;> rfl

theorem events (v : View) (c : Control) :
    (record v c).state.events = c.plan.branch.events := by
  cases c with
  | full first => cases first <;> cases v <;> rfl
  | _ => cases v <;> rfl

theorem remaining (v : View) (c : Control) :
    (record v c).state.waiting (point v .a) =
      (if c.plan.branch = .passed then [] else [pending 1]) ∧
    (record v c).state.waiting (point v .b) =
      (if c.plan.branch = .missB then [pending 2] else []) := by
  cases c with
  | full first => cases first <;> cases v <;> exact ⟨rfl,rfl⟩
  | _ => cases v <;> exact ⟨rfl,rfl⟩

theorem distinct (v : View) :
    (record v .stopA).reports = [(.b,[sent 2])] ∧
    (record v .justInTime).reports = [(.b,[sent 2]),(.a,[sent 2,sent 1])] ∧
    (record v .stopB).reports = [] :=
  ⟨requested v .stopA,requested v .justInTime,requested v .stopB⟩

end JsProof.Test262.AsyncAtomicLocation
