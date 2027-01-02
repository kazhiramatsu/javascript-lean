import JModelIteratorLazyDrive
import Test262IteratorTraceStack

/-!
Reinstall the cursor after running a body, then recover the saved frame and restore the caller phase. The generic resumption law applies without a premise about the concrete helper code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFrames
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Registers Memory Cell data closure setFrame)
open Iteration.Helper (Request phase)
variable {ops : Hooks Cell} {h u : Memory} {f : IteratorTrace.Frame} {i : ObjectId} {q : Request}

def work (ops : Hooks Cell) (i : ObjectId) (f : IteratorTrace.Frame) : IteratorSuspend.Body Registers :=
  fun inner => (IteratorLaziness.drive (closure ops f) 12 ⟨f.cursor,inner⟩).bind fun (next,exit) =>
    .read fun t => .write (setFrame t i {f with cursor := next}) (.done exit)

theorem models (ops : Hooks Cell) (i : ObjectId) (f : IteratorTrace.Frame) :
    IteratorSuspend.Models (IteratorTrace.machine ops i f) (work ops i f) := by
  intro inner h
  change effect (work ops i f inner) h = IteratorTrace.work ops i f inner h
  rw [work,sequence,IteratorLaziness.drive_eq,IteratorTrace.work]
  cases Iteration.Helper.drive (closure ops f) h ⟨f.cursor,inner⟩ 12 with
  | none => rfl
  | some z =>
    obtain ⟨c,exit,t⟩ := z
    rfl

def resume (ops : Hooks Cell) (i : ObjectId) (f : IteratorTrace.Frame) (q : Request) :=
  IteratorSuspend.resume (IteratorTrace.machine ops i f) (work ops i f) q

theorem resume_iff {r : IteratorSuspend.Result} :
    Ends (resume ops i f q) h r u ↔
      Iteration.Helper.Resumed (IteratorTrace.machine ops i f) h q (r,u) :=
  IteratorSuspend.resume_iff (models ops i f)

def dispatch (ops : Hooks Cell) (i : ObjectId) (q : Request) : Code Memory IteratorSuspend.Result :=
  .read fun h => fetch ((data h).frames.lookup i) fun f =>
    insist (decide (f.outer.iterator < i)) <|
      .write (phase h f.phase) <|
        (resume ops i f q).bind fun exit =>
          .read fun t => fetch ((data t).frames.lookup i) fun saved =>
            .write (setFrame (phase t h.extra.phase) i {saved with phase := t.extra.phase})
              (.done exit)

theorem dispatch_eq (ops : Hooks Cell) (i : ObjectId) (q : Request) (h : Memory) :
    effect (dispatch ops i q) h = IteratorTrace.dispatch ops h i q := by
  rw [dispatch,effect,Flow.Linear.lookup,IteratorTrace.dispatch]
  apply continue_eq
  intro frame
  rw [Flow.Linear.test]
  apply continue_eq
  rintro ⟨⟩
  rw [effect,sequence,resume,IteratorSuspend.resume_eq (models ops i frame)]
  apply continue_eq
  rintro ⟨exit,t⟩
  rw [effect,Flow.Linear.lookup]
  rfl

theorem dispatch_iff {r : IteratorSuspend.Result} :
    Ends (dispatch ops i q) h r u ↔ IteratorTrace.Dispatched ops h i q (r,u) := by
  rw [relation,Flow.Linear.runs_iff,dispatch_eq,IteratorTrace.dispatch_iff]

end JsProof.JSCert.Registered.IteratorFrames
