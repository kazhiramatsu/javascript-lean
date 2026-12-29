import Test262AtomicSignalReports
import Test262AtomicSignalRead

/-!
A successful check certifies the schedule-dependent classification and exhibits distinct successful and failing executions. The notification prefixes exclude simultaneous timeout. A timeout return value is never postulated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSignal
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Limit Notice)
open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicWoken (under timely)
open AsyncAtomicNotify (notifiedText)

open AtomicNotify (State)
open AsyncAtomicRace (project)
open AtomicAgent (Steps initial sent)

def fresh : State Unit := ⟨(),fun _ => [],[]⟩

def Physical (v : View) (n : Nat) (pos : Position) (little : Bool) :=
  ∃ t, Together v.format (v.data little) (v.counter little)
    (project v (schedule n pos)) zeros t ∧
    (v.data little).read t = 0 ∧ (v.counter little).read t = 1

def Observed (p : Program) (s : State S) (r : Sample) (pos : Position) :=
  trace p pos s r = some (observations p.style r (classify p.style pos r))

def Reported (kind : Style) (r : Sample) (pos : Position) (n i j : Nat) :=
  let result := classify kind pos r
  let log := parent kind r result n i j
  Steps (initial (reports kind r)) log (goalMail kind r result) ∧
  sent log = reports kind r ∧
  readLog (observations kind r result) ++ unread result = reports kind r

def Executed (p : Program) (pos : Position) (r : Sample) (branch : Branch) :=
  (∃ c, Measured c r) ∧ classify p.style pos r = branch ∧
  trace p pos fresh r = some (observations p.style r branch) ∧
  (∀ little n, Physical p.view n pos little) ∧
  (pos ≠ .afterNotify → ∀ n i j, Reported p.style r pos n i j)

theorem execute (tested : Checked p) (reading : Measured c r) (pos : Position) :
    Executed p pos r (classify p.style pos r) :=
  ⟨⟨_,reading⟩,rfl,classified p tested reading pos fresh rfl,
    fun little n => physical _ little n pos,delivered p.style pos r⟩

theorem success (tested : Checked p) :
    Executed p .beforeLoad AsyncAtomicWake.atLimit .done := by
  have atMost := AsyncAtomicWoken.earlier
  have early : under AsyncAtomicWake.atLimit = true :=
    Option.some.inj ((AsyncAtomicWoken.compare atMost.1).symm.trans atMost.2)
  rw [← (success_iff p.style .beforeLoad AsyncAtomicWake.atLimit).mpr
    ⟨by decide,fun _ => early⟩]
  exact execute tested atMost.1 _

theorem tooLate (tested : Checked p) (timed : p.style = .elapsed) :
    Executed p .beforeNotify AsyncAtomicWoken.atLimit .delayed := by
  have reached := AsyncAtomicWoken.reached
  have late : under AsyncAtomicWoken.atLimit = false :=
    Option.some.inj ((AsyncAtomicWoken.compare reached.1).symm.trans reached.2)
  rw [← (delayed_iff p.style .beforeNotify AsyncAtomicWoken.atLimit).mpr
    ⟨by decide,timed,late⟩]
  exact execute tested reached.1 _

theorem earlyNotice (tested : Checked p) :
    Executed p .afterNotify AsyncAtomicWake.atLimit .missed :=
  execute tested AsyncAtomicWoken.earlier.1 .afterNotify


/-- Stop immediately after the first failing assertion. No worker wait
call, future read, timer result or eventual resumption is required. -/
structure MissPrefix (p : Program) (little : Bool) (n : Nat) : Prop where
  spin : ∃ t, Serial p.view.format (p.view.counter little) (counters p.view n) zeros t ∧
    (p.view.data little).read t = 0 ∧ (p.view.counter little).read t = 1
  order : Ordered (counters p.view n)
  noReport : ∀ xs, Steps (initial xs)
    (List.replicate n (.load false) ++ [.announce,.load true])
    {active := true, observed := true, future := xs}
  untouched : ∀ {S : Type} (s : State S), s.waiting 0 = [] →
    let e := first .afterNotify 1 0 p.initial.limit s
    e.1 = 0 ∧ e.2.events = s.events ∧ e.2.waiting 0 = [] ∧
    (∀ j, j ≠ 0 → e.2.waiting j = s.waiting j) ∧ e.2.extra = s.extra
  failed : ∀ {S : Type} (s : State S), s.waiting 0 = [] →
    ∀ r, trace p .afterNotify s r = some [.notice 0 false]

theorem prefixFailure (tested : Checked p) (little : Bool) (n : Nat) :
    MissPrefix p little n := by
  obtain ⟨t,spin,read⟩ := counter p.view little n
  have zero : (p.view.data little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  refine ⟨⟨t,spin,(spin.frame (AtomicAgent.separate p.view little).2).trans zero,read⟩,
    sequential p.view n,fun _ => announced _ _,?_,?_⟩
  · intro S s clear
    have e := atCut .afterNotify 1 0 p.initial.limit s clear
    exact ⟨congrArg Prod.fst e.step,e.missed.2.1,e.after,e.other,e.state⟩
  · intro S s clear r
    rw [trace,(atCut .afterNotify 1 0 p.initial.limit s clear).step,tested.initial]
    rfl

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  checked : Checked p
  probes : n = 3
  ready : Ready p.view p.style
  prefixResult : ∀ {S : Type} (s : State S), s.waiting 0 = [] →
    ∀ c r, Measured c r → ∀ pos, Observed p s r pos
  complete : Executed p .beforeLoad AsyncAtomicWake.atLimit .done
  prefixFailure : ∀ little n, MissPrefix p little n
  failure : Executed p .afterNotify AsyncAtomicWake.atLimit .missed
  delayed : p.style = .elapsed → Executed p .beforeNotify AsyncAtomicWoken.atLimit .delayed

def run (_strict : Bool) (p : Program) : Option Nat :=
  if complete p then some 3 else none

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    next valid =>
      cases ok
      have checked := complete_iff.mp valid
      exact ⟨checked,rfl,gate p.view p.style,
        fun s free _ _ h pos => classified p checked h pos s free,
        success checked,prefixFailure checked,earlyNotice checked,tooLate checked⟩
    next => cases ok
  · intro ok
    rw [run,ite_eq_left (complete_iff.mpr ok.checked),ok.probes]

end JsProof.Test262.AtomicSignal
