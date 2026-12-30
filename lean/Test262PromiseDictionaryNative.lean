import Test262PromiseDictionaryNativeSetup

/-!
A finite certificate requires FIFO exhaustion, absence of unhandled rejections, independently checked reaction observations and a single asyncTest report when one is requested. The result carries the ledger theorem for the entire callback history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)

def done (observe : Bool) (t : Machine) : Bool :=
  t.jobs.queue.isEmpty && t.jobs.unhandled.isEmpty &&
  (if observe then decide (t.checks.length = 1 ∧ t.reports = [success])
   else decide (t.checks = [] ∧ t.reports = []))

def verify (op : Variant) (x : Input) (observe : Bool) (watch : Observer) : Bool :=
  (start op x observe).any fun s => ((engine op watch).run s 20).any (done observe)

def Verdict (observe : Bool) (watch : Observer) (s : Machine) : Prop :=
  match observe with
  | true => ∃ r, s.checks = [r] ∧ watch s.log.active.heap r = true ∧ s.reports = [success]
  | false => s.checks = [] ∧ s.reports = []

structure Execution (op : Variant) (x : Input) (observe : Bool) (watch : Observer)
    (s : Machine) (jobs : List (Async.Job Task)) (t : Machine) : Prop where
  startup : start op x observe = some s
  steps : Reactions.Runs (engine op watch) s jobs t
  history : Consistent op t.log
  ledger : Guaranteed t.log
  empty : t.jobs.queue = []
  handled : t.jobs.unhandled = []
  result : Verdict observe watch t

def Passed (op : Variant) (x : Input) (observe : Bool) (watch : Observer) : Prop :=
  ∃ s jobs t, Execution op x observe watch s jobs t

theorem empty_iff {A : Type} {xs : List A} (h : xs.isEmpty = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => cases h

theorem valid {op : Variant} {watch : Observer} {t : Machine} {observe : Bool}
    (correct : Correct op watch t) (ok : done observe t = true) :
    t.jobs.queue = [] ∧ t.jobs.unhandled = [] ∧ Verdict observe watch t := by
  rw [done,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨idle,quiet⟩,ok⟩ := ok
  refine ⟨empty_iff idle,empty_iff quiet,?_⟩
  cases observe with
  | false =>
    change t.checks = [] ∧ t.reports = []
    exact of_decide_eq_true ok
  | true =>
    have seen : t.checks.length = 1 ∧ t.reports = [success] := of_decide_eq_true ok
    cases q : t.checks with
    | nil => rw [q] at seen; cases seen.1
    | cons a tail =>
      rw [q] at seen
      cases tail with
      | cons _ _ => cases seen.1
      | nil => exact ⟨a,q,correct.2 _ (by rw [q]; exact .head _),seen.2⟩

theorem verified {op : Variant} {x : Input} {observe : Bool} {watch : Observer}
    (ok : verify op x observe watch = true) : Passed op x observe watch := by
  unfold verify at ok
  cases startOk : start op x observe with
  | none => rw [startOk] at ok; cases ok
  | some s =>
    rw [startOk,Option.any_some] at ok
    cases run : (engine op watch).run s 20 with
    | none => rw [run] at ok; cases ok
    | some t =>
      rw [run,Option.any_some] at ok
      obtain ⟨jobs,steps,_⟩ := Reactions.Engine.sound run
      have correct := drained (launched startOk) steps
      obtain ⟨idle,quiet,verdict⟩ := valid correct ok
      exact ⟨s,jobs,t,startOk,steps,correct.1,guaranteed correct.1,idle,quiet,verdict⟩

theorem observed {op : Variant} {x : Input} {watch : Observer}
    (ok : Passed op x true watch) :
    ∃ (t : Machine) (r : Async.Outcome), Guaranteed t.log ∧ t.jobs.queue = [] ∧ t.jobs.unhandled = [] ∧
      t.checks = [r] ∧ watch t.log.active.heap r = true ∧ t.reports = [success] := by
  obtain ⟨s,jobs,t,run⟩ := ok
  obtain ⟨r,checks,seen,report⟩ := run.result
  exact ⟨t,r,run.ledger,run.empty,run.handled,checks,seen,report⟩

end JsProof.Test262.PromiseDictionaryNative
