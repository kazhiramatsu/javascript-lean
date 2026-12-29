import Test262AsyncAtomicWokenAssertions

/-!
The worker sends both reports even if the parent has already rejected. Partition them between read and unread FIFO entries and follow promise adoption, error handling and the single final callback.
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


open AsyncAtomicAgent (Started)
open AsyncAtomicFast (Receiving Complete)

def readOut (r : Sample) (o : Order) : Branch → List Text
  | .noMatch => []
  | .deadline => [r.report]
  | .done => reports r o

def buffered (r : Sample) (o : Order) : Branch → List Text
  | .noMatch => reports r o
  | .deadline => [o.status]
  | .done => []

def ready (first second : Bool) : Branch → List Bool
  | .noMatch => []
  | .deadline => [first]
  | .done => [first,second]

def traffic (r : Sample) (o : Order) (e : Branch) (first second : Bool)
    (i j : Nat) : List AtomicAgent.Event :=
  .announce :: .load true ::
    match e with
    | .noMatch => [.send r.report,.send o.status,.leave]
    | .deadline => attempt r.report first i ++ [.send o.status,.leave]
    | .done => attempt r.report first i ++ (attempt o.status second j ++ [.leave])

def finalMail (r : Sample) (o : Order) (e : Branch) : Mail :=
  {active := true,observed := true,left := true,received := readOut r o e,
                    buffered := buffered r o e}

theorem posted (r : Sample) (o : Order) (e : Branch) (first second : Bool) (i j : Nat) :
    Steps (initial (reports r o)) (traffic r o e first second i j) (finalMail r o e) := by
  let m : Mail := {active := true,observed := true,future := reports r o}
  let n : Mail := {m with future := [o.status],received := [r.report]}
  have one : Steps m (attempt r.report first i) n :=
    retry m r.report [o.status] rfl rfl rfl rfl rfl first i
  have two := retry n o.status [] rfl rfl rfl rfl rfl second j
  refine .cons (.announce rfl) (.cons (.see rfl rfl) ?_)
  cases e with
  | noMatch =>
    exact .cons (.send rfl rfl rfl) (.cons (.send rfl rfl rfl) (.cons (.leave rfl rfl rfl) .done))
  | deadline => exact one.append (.cons (.send rfl rfl rfl) (.cons (.leave rfl rfl rfl) .done))
  | done => exact one.append (two.append (.cons (.leave rfl rfl rfl) .done))

theorem accounted (run : Steps (initial (reports r o)) xs (finalMail r o e)) :
    readOut r o e ++ buffered r o e = reports r o ∧
    (finalMail r o e).future = [] ∧ (finalMail r o e).left = true := by
  have split := (run.preserves (AtomicAgent.initial_ok _)).split
  change readOut r o e ++ (buffered r o e ++ []) = _ at split
  rw [List.append_nil] at split
  exact ⟨split,rfl,rfl⟩

def chain (s : Ledger) (r : Sample) (o : Order) (e : Branch)
    (first second : Bool) (out : AsyncAtomicAgent.Result) :=
  if e = .noMatch then AsyncAtomicRace.Caught s out
  else ∃ subscribed t, Receiving s (ready first second e) (readOut r o e) subscribed t ∧
    Complete t e.outcome subscribed out

structure Parent (v : View) (r : Sample) (o : Order) (e : Branch)
    (first second : Bool) (out : AsyncAtomicAgent.Result) : Prop where
  jobs : ∃ s, Started v s ∧ chain s r o e first second out
  calls : out.calls = [e.outcome]
  queue : out.ledger.queue = []
  clean : out.ledger.unhandled = []
  terminal : out.ledger.lookup 2 = some (.settled unit)

theorem parent (v : View) (r : Sample) (o : Order) (e : Branch) (first second : Bool) :
    ∃ out, Parent v r o e first second out := by
  by_cases missed : e = .noMatch
  · subst e
    obtain ⟨s,start⟩ := AsyncAtomicAgent.started v
    obtain ⟨out,done⟩ := AsyncAtomicRace.caught start
    exact ⟨out,⟨s,start,by rw [chain,ite_eq_left rfl]; exact done⟩,
      done.calls,done.empty,done.clean,done.script⟩
  · have xs : readOut r o e ≠ [] := by
      cases e with
      | noMatch => exact False.elim (missed rfl)
      | deadline | done => intro bad; cases bad
    obtain ⟨s,b,t,out,start,wait,done⟩ := AsyncAtomicFast.finish v
      (flags := ready first second e) (xs := readOut r o e) (by cases e <;> rfl)
      xs e.outcome (by cases e <;> rfl)
    exact ⟨out,⟨s,start,by rw [chain,ite_eq_right missed]; exact ⟨b,t,wait,done⟩⟩,
      done.calls,done.empty,done.clean,done.script⟩

end JsProof.Test262.AsyncAtomicWoken
