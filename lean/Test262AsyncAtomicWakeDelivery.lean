import Test262AsyncAtomicWakeWorker

/-!
The worker sends duration then status even if the first assertion rejects. Keep unread reports in the channel and prove which await reactions and terminal callback are still taken.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWake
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

open AtomicImmediate (Answer)
open AsyncAtomicAgent (present resuming queue)
open AsyncAtomicFast (Active newlyStarted BeforeSend)
open AsyncAtomicRace (waiting)

open AtomicAgent (Mail initial Steps)
open AsyncAtomicFast (Receiving Complete)

/-- Distinguish the two assertion sites. Only the last branch makes
the final notification. -/
inductive Branch where
  | tooShort | wrongStatus | passed
  deriving Repr, Lean.ToExpr, DecidableEq

def Branch.second : Branch → Bool
  | .tooShort => false
  | _ => true

def Branch.outcome : Branch → Outcome
  | .tooShort => .rejected (.testError 0)
  | .wrongStatus => .rejected (.testError 1)
  | .passed => unit

def called (r : Sample) (a : Answer) (e : Branch) :=
  if e.second then reports r a else [r.report]

def saved (a : Answer) (e : Branch) := if e.second then [] else [a.string]

def flags (e : Branch) (first second : Bool) :=
  if e.second then [first,second] else [first]

abbrev Event := AtomicAgent.Event

def attempt (t : Text) (ready : Bool) (n : Nat) : List Event :=
  if ready then [.send t,.read t]
  else List.replicate (n+1) .poll ++ [.send t,.read t]

/-- Any positive number of misses may precede an await's first hit. -/
theorem retry (m : Mail) (x : Text) (xs : List Text) (future : m.future = x::xs)
    (active : m.active = true) (observed : m.observed = true)
    (empty : m.buffered = []) (live : m.left = false) (ready : Bool) (n : Nat) :
    Steps m (attempt x ready n) {m with future := xs,received := m.received ++ [x]} := by
  have arrived : Steps m [.send x,.read x]
      {m with future := xs, received := m.received ++ [x]} := by
    refine .cons (.send active live future) (.cons (.take (xs := []) observed ?_) ?_)
    · change m.buffered ++ [x] = x::[]
      rw [empty]; rfl
    · cases m
      dsimp only at empty
      cases empty
      exact .done
  cases ready
  · have miss : AtomicAgent.Step m .poll m :=
      .miss observed empty (by rw [future]; exact List.cons_ne_nil _ _)
    induction n with
    | zero => exact .cons miss arrived
    | succ n ih =>
      change Steps m (List.replicate (n + 1 + 1) .poll ++ _) _
      rw [List.replicate_succ,List.cons_append]
      exact .cons miss ih
  · exact arrived

def traffic (r : Sample) (a : Answer) (e : Branch) (first second : Bool) (i j : Nat) :
    List Event :=
  .announce :: .load true ::
  (attempt r.report first i ++
    if e.second then attempt a.string second j ++ [.leave] else [.send a.string,.leave])

def finish (r : Sample) (a : Answer) (e : Branch) : Mail :=
  {active := true,observed := true,left := true,buffered := saved a e,received := called r a e}

theorem sent (r : Sample) (a : Answer) (e : Branch) (first second : Bool) (i j : Nat) :
    Steps (initial (reports r a)) (traffic r a e first second i j) (finish r a e) := by
  let m : Mail := {active := true,observed := true,future := reports r a}
  let n : Mail := {m with future := [a.string],received := [r.report]}
  have one : Steps m (attempt r.report first i) n :=
    retry m r.report [a.string] rfl rfl rfl rfl rfl first i
  have two := retry n a.string [] rfl rfl rfl rfl rfl second j
  refine .cons (.announce rfl) (.cons (.see rfl rfl) (one.append ?_))
  cases e with
  | tooShort => exact .cons (.send rfl rfl rfl) (.cons (.leave rfl rfl rfl) .done)
  | wrongStatus | passed => exact two.append (.cons (.leave rfl rfl rfl) .done)

theorem delivered (run : Steps (initial (reports r a)) trace (finish r a e)) :
    (finish r a e).received ++ (finish r a e).buffered = reports r a ∧
    (finish r a e).left = true ∧ (finish r a e).future = [] := by
  have all := (run.preserves (AtomicAgent.initial_ok _)).split
  change (finish r a e).received ++ ((finish r a e).buffered ++ []) = _ at all
  rw [List.append_nil] at all
  exact ⟨all,rfl,rfl⟩

structure Parent (v : View) (r : Sample) (a : Answer) (e : Branch)
    (first second : Bool) (out : AsyncAtomicAgent.Result) : Prop where
  jobs : ∃ s b t, AsyncAtomicAgent.Started v s ∧
    Receiving s (flags e first second) (called r a e) b t ∧ Complete t e.outcome b out
  calls : out.calls = [e.outcome]
  queue : out.ledger.queue = []
  clean : out.ledger.unhandled = []
  terminal : out.ledger.lookup 2 = some (.settled unit)

theorem parent (v : View) (r : Sample) (a : Answer) (e : Branch) (first second : Bool) :
    ∃ out, Parent v r a e first second out := by
  obtain ⟨s,b,t,out,start,wait,done⟩ := AsyncAtomicFast.finish v
    (flags := flags e first second) (xs := called r a e) (by cases e <;> rfl)
    (by cases e <;> intro bad <;> cases bad) e.outcome (by cases e <;> rfl)
  exact ⟨out,⟨s,b,t,start,wait,done⟩,done.calls,done.empty,done.clean,done.script⟩

end JsProof.Test262.AsyncAtomicWake
