import FlowModuleDeferredGraphGather
import FlowAsyncTasks

/-!
A suspended module owns two capabilities. Subscribe the completion job
before allocating the promise it awaits. The resume job is appended to
the existing queue and cannot cause the parent to start yet.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open AsyncTaskComposition (issue)

def start (x : String) (after : Values.Datum) : Code Promises Unit :=
  .read fun s =>
    (issue [.alloc,.on s.fresh (.complete x)]).bind fun _ =>
      .read fun a => issue [.alloc,.settle a.fresh awaited,.on a.fresh (.resume x s.fresh after)]

theorem start_eq (x after s) : effect (start x after) s =
    (ModuleDeferredGraph.start s x after).map (Prod.mk ()) := by
  rw [start,effect,Flow.Linear.sequence,AsyncTaskComposition.issue_eq,ModuleDeferredGraph.start]
  dsimp only [AsyncEdge.issue,AsyncEdge.Op.apply,Option.bind_eq_bind,Option.bind]
  cases s.alloc.subscribe s.fresh (.complete x) with
  | none => rfl
  | some a =>
    change effect (issue _) a =
      (Option.bind (a.alloc.settle a.fresh awaited) _).map _
    rw [AsyncTaskComposition.issue_eq]
    dsimp only [AsyncEdge.issue,AsyncEdge.Op.apply,Option.bind_eq_bind,Option.bind]
    cases a.alloc.settle a.fresh awaited with
    | none => rfl
    | some b =>
      dsimp only
      cases b.subscribe _ _ <;> rfl

def push (v : Values.Datum) : Code World Unit :=
  .read fun w => fetch w.events fun es => .write {w with events := some (es ++ [v])} (.done ())

theorem push_eq (v w) : effect (push v) w = (w.push v).map (Prod.mk ()) := by
  rw [push,effect,World.push]
  cases w.events <;> rfl

def suspend (x : String) (before after : Values.Datum) : Code World Unit :=
  (push before).bind fun _ => .read fun u =>
    (isolate u.promises (start x after)).bind fun done =>
      .write {u with promises := done.2} (.done ())

theorem suspend_eq (x before after w) :
    effect (suspend x before after) w = (w.suspend x before after).map (Prod.mk ()) := by
  rw [suspend,Flow.Linear.sequence,push_eq,World.suspend]
  cases w.push before with
  | none => rfl
  | some u =>
    dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
    rw [effect,Flow.Linear.sequence,Flow.Linear.isolate_eq,start_eq]
    cases ModuleDeferredGraph.start _ _ _ <;> rfl

theorem schedules {x before after} {w t : World}
    (run : Runs machine (suspend x before after) w () t) :
    t.promises.queue = w.promises.queue ++ [(.resume x w.promises.fresh after,awaited)] := by
  rw [Flow.Linear.runs_iff,suspend_eq] at run
  cases h : w.suspend x before after with
  | none => rw [h] at run; cases run
  | some u =>
    rw [h] at run
    cases run
    unfold World.suspend at h
    obtain ⟨mid,made,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,start,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    obtain ⟨_,_,made⟩ := Objects.Assign.bind_some_iff.mp made
    cases made
    exact ModuleDeferredGraph.start_queue start

end JsProof.Test262.ModuleDeferredGraphComposition
