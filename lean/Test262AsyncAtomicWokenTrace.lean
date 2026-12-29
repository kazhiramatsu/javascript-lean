import Test262AsyncAtomicWokenRun

/-!
Link the physical SC projection to the same sequence of successful helper reads, registration, notification and timeout. Permit any number of failed initial spin loads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWoken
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
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicRace (Place accepted schedule project sent pending clear)
open AsyncAtomicExpiry (fire signal expires)
open AsyncAtomicNotify (WaitState add)

open AsyncAtomicAgent (present resuming queue)
open AsyncAtomicRace (waiting)
open AtomicAgent (initial Steps Mail)
open AsyncAtomicWake (retry attempt)


/-- Splice the expiry at the waiting-list operation that races it. The
other loads touch only the disjoint counter and cannot alter the winner. -/
def execute (o : Order) : List AsyncAtomicRace.Event → WaitState S →
    Option Nat → Option (Nat × WaitState S)
  | [],_,none => none
  | [],s,some n => do
    let t ← if o = .early then fire 1 0 1 s else some s
    pure (n,t)
  | .register::tail,s,n => execute o tail (add 1 0 1 s) n
  | .notify::tail,s,_ => do
    let w ← if o = .expiredFirst then fire 1 0 1 s else some s
    let (n,t) := notify w
    execute o tail t (some n)
  | _::tail,s,n => execute o tail s n

theorem scheduled (s : WaitState S) (o : Order) (place : Place)
    (valid : o.atPlace place) (polls : Nat) :
    execute o (schedule polls place) s none = resolve o s := by
  induction polls with
  | succ _ ih => exact ih
  | zero =>
    cases o with
    | early =>
      change place = .missed at valid
      cases valid
      rfl
    | won | expiredFirst =>
      cases place with
      | missed => exact False.elim (valid rfl)
      | beforeFirst | beforeSecond | beforeNotify => rfl

theorem Runs.timeline (ok : Runs strict p n) (o : Order) (place : Place)
    (valid : o.atPlace place) (polls : Nat) (little : Bool) :
    ∃ t data, execute o (schedule polls place) clear none = some (o.count,t) ∧
      Linear clear o o.count t ∧
      AtomicAgent.Together p.view.format (p.view.data little) (p.view.counter little)
        (project p.view (schedule polls place)) zeros data ∧
      (p.view.data little).read data = 0 ∧ (p.view.counter little).read data = 1 := by
  obtain ⟨t,line⟩ := linear clear rfl o
  obtain ⟨data,path⟩ := ok.memory little polls place
  exact ⟨t,data,(scheduled clear o place valid polls).trans line.did,line,path⟩

end JsProof.Test262.AsyncAtomicWoken
