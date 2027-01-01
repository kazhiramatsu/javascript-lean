import FlowProfileScan
import ObjectArrayCallbackTrace

/-!
Exact agreement on the result, the final heap and the complete event
list. The separate bounded adapter is available for callers using a
fixed Test262 trace budget. Exceeding the budget blocks the observation without manufacturing a JS exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Profile
open Observation (exit record)
open Objects (Completion Outcome)
open Objects.ArrayCallback (Ops Progress Control Event Trail Tick nextStep)

variable {S : Type} {ops : Ops S} {q : Objects.ArrayCallback.Loop S}
  {r : Input} {h : Store S} {p : Progress} {pos : Nat}

def execute (ops : Ops S) (r : Input) := Algorithm.execute (hooks ops) r

theorem executes_iff {tr : Trail S} :
    Runs (machine ops) (execute ops r) ⟨h,[]⟩ (exit id tr.result) ⟨tr.heap,tr.events.reverse⟩ ↔
      Objects.ArrayCallback.Executes ops h r tr := by
  constructor
  · intro ran
    obtain ⟨other,proof,same⟩ := runs_iff.mp ran
    have out := Observation.same_exit (congrArg Prod.fst same)
    have heap : other.heap = tr.heap := congrArg (fun p => p.2.heap) same
    have ev : other.events.reverse ++ [] = tr.events.reverse := congrArg (fun p => p.2.log) same
    have rev := congrArg List.reverse ev
    rw [List.append_nil,List.reverse_reverse,List.reverse_reverse] at rev
    obtain ⟨x,t,l⟩ := other
    cases tr
    cases heap
    cases out
    cases rev
    exact proof
  · intro proof
    apply runs_iff.mpr
    refine ⟨tr,proof,?_⟩
    unfold finish
    rw [List.append_nil]

theorem called {tr : Trail S} {ev : Event} {c : Call}
    (ran : Runs (machine ops) (execute ops r) ⟨h,[]⟩ (exit id tr.result) ⟨tr.heap,tr.events.reverse⟩)
    (member : ev ∈ tr.events) (sends : ev.call = some c) :
    ∃ before after res, ops.invoke before c = some (res,after) ∧
      ∀ log, Runs (machine ops) (.send c) ⟨before,log⟩ (exit id res) ⟨after,log⟩ := by
  cases executes_iff.mp ran with
  | typeError | thrown => cases member
  | ready setup trace =>
    obtain ⟨prior,⟨res,after⟩,hit⟩ := trace.called member sends
    rw [prepared_ops setup] at hit
    exact ⟨prior,after,res,hit,fun log => (Flat.invoke c log).forward _ hit⟩

def bounded (ops : Ops S) (r : Input) (limit : Nat) :
    Plan (State S) Call Reply (Objects.Completion Val) :=
  .read fun s =>
    (execute ops r).bind fun out =>
      .read fun t =>
        if t.log.length ≤ limit + s.log.length then
          match record out with
          | some c => .done c
          | none => .blocked "unrepresentable callback completion"
        else .blocked "profile trace budget"

theorem bounded_iff {limit : Nat} {log : List Event}
    {c : Objects.Completion Val} {t : State S} :
    Runs (machine ops) (bounded ops r limit) ⟨h,log⟩ c t ↔
      ∃ tr, Objects.ArrayCallback.run ops h r limit = some tr ∧
        tr.result = c ∧ t = ⟨tr.heap,tr.events.reverse ++ log⟩ := by
  rw [bounded,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,head,tail⟩
    obtain ⟨tr,seen,eq⟩ := runs_iff.mp head
    unfold finish at eq
    cases eq
    rw [Runs.read_iff,Observation.record_exit] at tail
    dsimp only at tail
    rw [List.length_append,List.length_reverse] at tail
    split at tail
    · next room =>
      obtain ⟨out,world⟩ := Runs.done_iff.mp tail
      exact ⟨tr,Objects.ArrayCallback.run_iff.mpr ⟨seen,Nat.le_of_add_le_add_right room⟩,out,world.symm⟩
    · cases tail
  · rintro ⟨tr,hit,rfl,rfl⟩
    obtain ⟨run,room⟩ := Objects.ArrayCallback.run_iff.mp hit
    refine ⟨_,_,runs_iff.mpr ⟨tr,run,rfl⟩,?_⟩
    rw [Runs.read_iff]
    dsimp only [finish]
    rw [List.length_append,List.length_reverse,ite_eq_left (Nat.add_le_add_right room log.length),
      Observation.record_exit]
    exact .done

end JsProof.Flow.Callback.Profile
