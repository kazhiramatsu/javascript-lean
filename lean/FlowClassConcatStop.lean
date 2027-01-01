import FlowClassConcatCall

/-! A failed concat either stops before the first item, fails during a
    specific visit, or rejects the final length write. The unvisited tail
    cannot affect the partial result after an interrupted visit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ConcatScripts.ConcatFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect load load_effect)
open SearchEffects (bindName matchesError project)

open Flow.ConcatSchedule (beginCall walk finish)

theorem completion {c h v t} (ran : Runs machine (call c) h (.normal v) t) :
    ∃ r start i target boxed ready last count, Runs machine (request c) h r start ∧
      Runs machine (Flow.IndexSearch.boxed methods.range.edit.base r.receiver)
        start (.normal i) boxed ∧
      Runs machine (create i 0) boxed (.normal target) ready ∧
      ArrayConcat.All ops target ready 0 (.object i :: r.args) last count ∧
      Runs machine (methods.range.edit.put target Assign.lengthKey (ArrayCallback.indexValue count))
        last (.normal ()) t ∧ v = .object target ∧ count ≤ budget := by
  obtain ⟨r,start,i,target,boxed,ready,last,n,req,first,allocated,visited,done,answer,room⟩ :=
    (invocation.mp (Flow.VM.execution_iff.mpr ran)).actions
  exact ⟨r,start,i,target,boxed,ready,last,n,
    by rw [Flow.Linear.runs_iff,request_effect]; exact req,
    (Flow.IndexSearch.boxed_iff models.range.edit.base r.receiver).mpr first,
    (models.range.edit.allocate i 0).mpr allocated,visited,
    (models.range.edit.put ..).mpr done,answer,room⟩

def EndedAt (r : Request) (start : Realm) (out : Objects.Completion V) (t : Realm) : Prop :=
  (Runs machine (beginCall methods r.receiver) start .typeError t ∧ out = .typeError) ∨
  (∃ e, Runs machine (beginCall methods r.receiver) start (.throwValue e) t ∧ out = .throwValue e) ∨
  ∃ i target ready xs s j, Runs machine (beginCall methods r.receiver) start
    (.normal (i,target)) ready ∧ ArrayConcat.All ops target ready 0 xs s j ∧
    ((.object i :: r.args = xs ∧ Runs machine (finish methods target j) s out t) ∨
      ∃ v tail work, .object i :: r.args = xs ++ v :: tail ∧
        ArrayConcat.Interrupted ops target s j v (out,t) work ∧
        ∀ rest, Runs machine (walk methods .reserve target work 0 (xs ++ v :: rest)) ready out t)

theorem interruption {c h out t} (ran : Runs machine (call c) h out t)
    (stop : ArrayConcat.Abrupt (out,t)) :
    ∃ r start, Runs machine (request c) h r start ∧ EndedAt r start out t := by
  obtain ⟨r,start,req,op⟩ := Flow.Runs.bind_iff.mp ran
  obtain ⟨pair,ready,setup,tail⟩ := Flow.Runs.bind_iff.mp op
  refine ⟨r,start,req,?_⟩
  cases pair with
  | typeError =>
    rw [Flow.Linear.runs_iff] at tail
    change some (.typeError,ready) = some (out,t) at tail
    cases tail
    exact .inl ⟨setup,rfl⟩
  | throwValue e =>
    rw [Flow.Linear.runs_iff] at tail
    change some (.throwValue e,ready) = some (out,t) at tail
    cases tail
    exact .inr (.inl ⟨e,setup,rfl⟩)
  | normal pair =>
    rcases pair with ⟨i,target⟩
    obtain ⟨xs,s,j,all,last⟩ := Flow.ConcatSchedule.committed models
      (mode := .stream) (target := target) (limit := budget) (xs := .object i :: r.args)
      tail (Nat.zero_le _) stop
    exact .inr (.inr ⟨i,target,ready,xs,s,j,setup,all,last⟩)

end JsProof.Test262.ConcatScripts.ConcatFlow
