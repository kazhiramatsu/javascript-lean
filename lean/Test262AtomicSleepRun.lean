import Test262AtomicSleepParent

/-!
Three source assertion sites with short-circuiting. Runs covers the conditional outcomes of measured completed waits and the state at a cut before service of a pending worker. It is an edition and schedule diagnostic, not a claim of success for every ordering.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSleep
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected Answer)
open AtomicAgent (View Steps)
open AtomicNotify (Effect Waiter)
open AtomicSuspend (admit resume2023 expiration syncTail2025 notified)
open AsyncAtomicWake (Action Mutation Store Actions Place fresh
  Clock Sample Measured limit branch branch_iff Branch reports traffic finish)
open AsyncAtomicExpiry (expired)
open AsyncAtomicWake (called saved)

open AtomicAgent (Merge initial counterLog)

abbrev Program := AsyncAtomicWake.Program

abbrev decideRoute := AsyncAtomicWake.decideRoute

theorem classify {p : Program} (count : p.count = 0) (expected : p.answer = expired)
    (ok : Measured c r) (place : Place) :
    decideRoute p r place = some (branch r (status p.op place)) := by
  rw [same_outcome]
  exact AsyncAtomicWake.classify count expected ok place

/-- The result and byte order are tied to one placement of the worker's
    wait relative to the parent's only possible data mutation. -/
structure Observation (p : Program) (c : Clock) (r : Sample) (place : Place)
    (little first second : Bool) (i j polls : Nat) (e : Branch) : Prop where
  timing : Measured c r
  classified : decideRoute p r place = some e
  response : ∃ state, Wait p.view little p.op (fresh zeros) place (status p.op place) state ∧
    Parent r (status p.op place) state
      (finish r (status p.op place) e).received (finish r (status p.op place) e).buffered
      (checks e) (completion e)
  messages : Steps (initial (reports r (status p.op place)))
    (spins polls (traffic r (status p.op place) e first second i j)) (finish r (status p.op place) e)
  projections : Merge (dataLog p.view p.op place)
    (counterLog p.view (spins polls (traffic r (status p.op place) e first second i j)))
    (order p.view p.op place polls)
  bytes : ∃ h, Physical p.view p.op place little (order p.view p.op place polls) h

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.count = 0 ∧ p.answer = expired then some 3 else none

structure Runs (_strict : Bool) (p : Program) (sites : Nat) : Prop where
  count : p.count = 0
  expected : p.answer = expired
  assertions : sites = 3
  all : ∀ c r, Measured c r → ∀ place little first second i j polls,
    Observation p c r place little first second i j polls (branch r (status p.op place))
  pending : ∀ little, ∃ t,
    issue p.view little p.op (park (fresh zeros)) t ∧ t.waiting 0 = [.blocking 1] ∧
    t.events = [] ∧ (p.view.data little).read t.extra = bytesAfter p.view p.op

theorem zero (v : View) (little : Bool) : (v.data little).read (fresh zeros).extra = 0 :=
  Objects.DataViews.pack_zero (fun _ => rfl) _ _ _

theorem run_iff : run strict p = some sites ↔ Runs strict p sites := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    next yes =>
      cases ok
      obtain ⟨count,expected⟩ := yes
      refine ⟨count,expected,rfl,?_,?_⟩
      · intro c r clock place little first second i j polls
        let a := status p.op place
        let e := branch r a
        have delivery := spun (AsyncAtomicWake.sent r a e first second i j) polls
        have weave := merged p.view p.op place r a e first second i j polls
        obtain ⟨state,step⟩ := simulate p.view little p.op place (fresh zeros)
          (zero p.view little) rfl
        have empty : state.waiting 0 = [] := by rw [step.frame.frame.2.2.1]; rfl
        exact ⟨clock,classify count expected clock place,
          ⟨state,step,parent clock a state empty⟩,delivery,weave,
          physical little delivery rfl weave⟩
      · intro little
        obtain ⟨t,act,last⟩ := changed p.view little p.op (park (fresh zeros))
          (zero p.view little)
        have held := issue.silent act rfl
        exact ⟨t,act,held.1,held.2.1,last⟩
    next => cases ok
  · intro runOk
    rw [run,ite_eq_left ⟨runOk.count,runOk.expected⟩,runOk.assertions]

theorem Observation.unique
    (one : Observation p c r place little first second i j polls e)
    (two : Observation p c r place little' first' second' i' j' polls' e') :
    e = e' := Option.some.inj (one.classified.symm.trans two.classified)

theorem Observation.enqueued (ok : Observation p c r .asleep little first second i j polls e) :
    ∃ t, issue p.view little p.op (park (fresh zeros)) (park t) ∧
      (park t).waiting 0 = [.blocking 1] ∧ (park t).events = [] ∧
      Timeout (park t) t ∧
      syncTail2025 ⟨(park t).waiting 0,notified⟩ = (notified,[.blocking 1]) ∧
      notified ≠ Answer.timed.string := by
  obtain ⟨t,step,_⟩ := ok.response
  obtain ⟨_,act,still,quiet,expiredAt⟩ := step.during rfl
  exact ⟨t,act,still,quiet,expiredAt,by rw [still]; rfl,expiredAt.edition.2.2⟩

end JsProof.Test262.AtomicSleep
