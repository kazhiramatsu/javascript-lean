import Test262AsyncAtomicWokenMailbox

/-!
Every accepted program has four distinct observations. Different schedules can miss the waiter, and a successful notification can still be followed by a delayed report. Neither choice is folded into unconditional success.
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


structure Observed (p : Program) (r : Sample) (o : Order) (e : Branch)
    (first second : Bool) (i j : Nat) : Prop where
  decision : route p r o = some e
  linearization : ∃ t, Linear clear o o.count t ∧
    (e = .done → (notify t).1 = p.last ∧ (notify t).2.events = t.events)
  worker : ∃ out, Finished o out
  channel : Steps (initial (reports r o)) (traffic r o e first second i j) (finalMail r o e)
  client : ∃ out, Parent p.view r o e first second out

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.view ≠ .short ∧ p.first = 1 ∧
      p.claims = observed p.view notifiedText ∧ p.last = 0
  then some (probes p.view) else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  tested : Admitted p
  count : n = probes p.view
  memory : ∀ little polls place, ∃ t,
    AtomicAgent.Together p.view.format (p.view.data little) (p.view.counter little)
      (project p.view (schedule polls place)) zeros t ∧
      (p.view.data little).read t = 0 ∧ (p.view.counter little).read t = 1
  paths : ∀ c r, Measured c r → ∀ o first second i j,
    Observed p r o (classify o r) first second i j

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    next valid =>
      cases ok
      have tested : Admitted p := ⟨valid.1,valid.2.1,valid.2.2.1,valid.2.2.2⟩
      refine ⟨tested,rfl,AsyncAtomicRace.physical _,?_⟩
      intro c r time o first second i j
      obtain ⟨t,line⟩ := linear clear rfl o
      exact ⟨classified tested time _,⟨t,line,fun _ =>
        ⟨line.stale.2.1.trans tested.last.symm,line.stale.2.2.1⟩⟩,
        finished o,posted ..,parent ..⟩
    next => cases ok
  · intro ok
    obtain ⟨full,one,status,zero⟩ := ok.tested
    rw [run,ite_eq_left ⟨full,one,status,zero⟩,ok.count]

theorem Runs.exact (ok : Runs strict p n) (valid : Measured c r) (o : Order) :
    (route p r o = some .done ↔ o = .won ∧ timely r = some true) ∧
    (route p r o = some .noMatch ↔ o = .early ∨ o = .expiredFirst) ∧
    (route p r o = some .deadline ↔ o = .won ∧ timely r = some false) :=
  ⟨success_iff ok.tested valid o,failure_iff ok.tested valid o⟩

theorem Runs.orders (ok : Runs strict p n) (first second : Bool) (i j : Nat) :
    Observed p AsyncAtomicWake.atLimit .won .done first second i j ∧
    Observed p atLimit .won .deadline first second i j ∧
    Observed p atLimit .early .noMatch first second i j ∧
    Observed p atLimit .expiredFirst .noMatch first second i j := by
  refine ⟨?_,?_,ok.paths _ _ reached.1 .early first second i j,
    ok.paths _ _ reached.1 .expiredFirst first second i j⟩
  · have pass := ok.paths _ _ earlier.1 .won first second i j
    have yes := Option.some.inj ((compare earlier.1).symm.trans earlier.2)
    rw [classify,yes] at pass
    exact pass
  · have fail := ok.paths _ _ reached.1 .won first second i j
    have no := Option.some.inj ((compare reached.1).symm.trans reached.2)
    rw [classify,no] at fail
    exact fail

theorem Observed.reports_iff (ok : Observed p r o e first second i j) :
    (finalMail r o e).received.length + (finalMail r o e).buffered.length = 2 ∧
    (finalMail r o e).buffered.length =
      (match e with | .noMatch => 2 | .deadline => 1 | .done => 0) ∧
    (finalMail r o e).left = true := by
  obtain ⟨all,_,left⟩ := accounted ok.channel
  refine ⟨?_,by cases e <;> rfl,left⟩
  exact (List.length_append (as := readOut r o e) (bs := buffered r o e)).symm.trans
    (congrArg List.length all)

end JsProof.Test262.AsyncAtomicWoken
