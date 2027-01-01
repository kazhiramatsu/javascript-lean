import FlowPromiseFlowUser
import Test262PromiseFlowExec

/-!
Each independent trial starts from an empty host, native ledger and
event log. Only assertions run here. Host rejection status is checked
separately on the resulting sequence of reports.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFlowComposition
open PromiseFlow
open AsyncPromiseIter (Ledger)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)

open AsyncPromiseDispatchComposition (testAll test_eq)

def sample (op : Comb) : Input → TrialCode Report
  | .stopped s => stopped s
  | .getter xs => getter op xs
  | .ordered p ids => ordered op p ids
  | .swap side => custom op (.replace side) true
  | .poison calls raises => custom op (if raises then .throws else .noop) calls

theorem sample_eq (op : Comb) (x : Input) :
    effect (sample op x) () = (x.run op).map (fun r => (r,())) := by
  cases x with
  | stopped s => exact stopped_eq s
  | getter xs => exact getter_eq op xs
  | ordered p ids => exact ordered_eq op p ids
  | swap side => exact custom_eq op (.replace side) true
  | poison calls raises => exact custom_eq op (if raises then .throws else .noop) calls

theorem sample_iff {op : Comb} {x : Input} {r : Report} :
    Flow.Runs machine (sample op x) () r () ↔ Trial op x r := by
  rw [Flow.Linear.runs_iff,sample_eq,← trial_iff]
  cases x.run op <;> constructor <;> intro h <;> cases h <;> rfl

def verify (r : Report) (tests : List Test) : TrialCode Bool :=
  .read fun _ =>
    if r.world.queue.isEmpty then
      (testAll r.checks).bind fun ok =>
        if ok then AsyncLedger.test (Test.holds r) tests else .done false
    else .done false

theorem verify_eq (r : Report) (tests : List Test) :
    effect (verify r tests) () = some (r.checked tests,()) := by
  rw [verify,effect,Report.checked]
  cases r.world.queue.isEmpty with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,Flow.Linear.sequence,test_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases AsyncPromiseDispatch.accepted r.checks with
    | false => rfl
    | true => exact AsyncLedger.test_eq (Test.holds r) tests ()

def attempt (op : Comb) (tests : List Test) (x : Input) : TrialCode Report :=
  (sample op x).bind fun r =>
    (verify r tests).bind fun ok => insist ok (.done r)

theorem attempt_iff {op : Comb} {x : Input} {tests : List Test} {r : Report} :
    Flow.Runs machine (attempt op tests x) () r () ↔ Trial op x r ∧ Valid tests r := by
  rw [attempt,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨t,⟨⟩,go,ok⟩
    rw [Flow.Linear.runs_iff,Flow.Linear.sequence,verify_eq] at ok
    cases seen : t.checked tests with
    | false => rw [seen] at ok; cases ok
    | true =>
      rw [seen] at ok
      change some (t,()) = some (r,()) at ok
      cases ok
      exact ⟨sample_iff.mp go,checked_iff.mp seen⟩
  · rintro ⟨go,ok⟩
    refine ⟨r,(),sample_iff.mpr go,?_⟩
    rw [Flow.Linear.runs_iff,Flow.Linear.sequence,verify_eq,checked_iff.mpr ok]; rfl

def collect (op : Comb) (tests : List Test) := Flow.Events.compile (attempt op tests)

theorem trials_iff {op : Comb} {tests : List Test} {xs : List Input} {rs : List Report} :
    Flow.Runs machine (collect op tests xs) () rs () ↔ Trials op tests xs rs := by
  induction xs generalizing rs with
  | nil =>
    rw [collect,Flow.Events.compile,Flow.Runs.done_iff]
    constructor
    · rintro ⟨eq,_⟩; cases eq; exact .nil
    · intro h; cases h; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [collect,Flow.Events.cons]
    constructor
    · rintro ⟨r,⟨⟩,tail,one,more,rfl⟩
      obtain ⟨go,ok⟩ := attempt_iff.mp one
      exact .cons go ok (ih.mp more)
    · intro h
      cases h with
      | cons go ok more =>
        exact ⟨_,(),_,attempt_iff.mpr ⟨go,ok⟩,ih.mpr more,rfl⟩

end JsProof.Test262.PromiseFlowComposition
