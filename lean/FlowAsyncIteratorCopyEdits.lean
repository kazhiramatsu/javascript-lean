import FlowAsyncIteratorCopyPull
import FlowSeries

/-! Between launch and result observation the script can edit the
source array. The whole edit sequence runs without yielding to the
pending adapter job. Each edit sees the preceding edit's heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorCopyComposition
open AsyncIteratorCopy
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)

def change (e : Edit) : Action :=
  .read fun s => fetch (e.run s.extra.ready.heap) fun h => .write (withHeap s h) (.done ())

def edits := Flow.Series.compile change

theorem edits_eq (s : World) (es : List Edit) : store (edits es) s = applyEdits s es := by
  unfold edits applyEdits
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [Flow.Series.compile,store_then,change,store_read,store_fetch,edit]
    cases e.run s.extra.ready.heap with
    | none => rfl
    | some h =>
      change store (Flow.Series.compile change es) (withHeap s h) =
        (edit h es >>= fun t => some (withHeap s t))
      rw [ih]
      rfl

def Changed (s : World) (es : List Edit) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (edits es) s)
    (Flow.VM.start (.done ()) t)

theorem changed_iff {s t : World} {es : List Edit} :
    Changed s es t ↔ applyEdits s es = some t := by
  rw [Changed,Flow.Linear.store_trace,edits_eq]

theorem append {s t : World} {xs ys : List Edit} :
    Changed s (xs ++ ys) t ↔ ∃ u, Changed s xs u ∧ Changed u ys t :=
  Flow.Series.trace_append

theorem Changed.frame {s t : World} {es} (h : Changed s es t) :
    t.tasks = s.tasks ∧ t.active = s.active ∧ t.answers = s.answers ∧
      t.extra.ready.heap.extra.active = s.extra.ready.heap.extra.active ∧
      ∀ j, j ≠ source → t.extra.ready.heap.node j = s.extra.ready.heap.node j :=
  run_to_completion (changed_iff.mp h)

theorem Changed.first {r : Ready} {i fn done value h} {s t : World} {es}
    (path : r.route = .sync i fn)
    (read : nextSync r.heap i fn r.promises = some (done,value,h))
    (requested : Flow.Runs Flow.Linear.machine (pull 0) (start r) () s)
    (edited : Changed s es t) :
    t.tasks.queue = [continuation (withHeap (start r) h) value done] ∧
      t.extra.ready.heap.extra.active = h.extra.active ∧ t.active = some 2 :=
  first_request path read ((pull_eq _ _).symm.trans (Flow.Linear.store_iff.mp requested))
    (changed_iff.mp edited)

end JsProof.Test262.AsyncIteratorCopyComposition
