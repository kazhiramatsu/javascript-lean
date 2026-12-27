import Test262DynamicStreamsPort
import Test262DynamicActiveRequest

/-!
A single awaited import with a literal request. Given a host result and idle reaction queue, earlier responses remain accessible and the new result is delivered at a fresh promise address. Both subscription orders are allowed. Dependency evaluation and host correspondence are caller obligations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicAwaitLiteral
open Values
open Async (Outcome)
open DynamicActive (Batch Tasks)
open Objects.Assign (bind_some_iff)

def wait (s : Batch) (path : Text) (early : Bool) (r : Outcome) : Option (Batch × Outcome) := do
  let (id,b) ← DynamicActive.capability (.literal path) ⟨false,false⟩ s
  let delivered ← DynamicStreams.rendezvous b.tasks id early () r
  let [((),out)] := delivered.queue | none
  return ({b with tasks := {delivered with queue := []}},out)

structure Ready (s : Batch) : Prop where
  idle : s.tasks.queue = []
  clean : s.tasks.unhandled = []

theorem start : Ready {} := ⟨rfl,rfl⟩

structure Advanced (s t : Batch) (path : Text) (r : Outcome) : Prop where
  request : t.requests = s.requests ++ [⟨s.tasks.fresh,.literal path,path,[]⟩]
  count : t.tasks.fresh = s.tasks.fresh + 1
  quiet : Ready t
  answer : t.tasks.lookup s.tasks.fresh = some (.settled r)
  keep : ∀ i, i < s.tasks.fresh → t.tasks.lookup i = s.tasks.lookup i

theorem Ready.next {s r} (h : Ready s) (path : Text) (early : Bool)
    (supported : Outcome.supported r = true) :
    ∃ t, wait s path early r = some (t,r) ∧ Advanced s t path r := by
  have clean : s.tasks.fresh ∉ s.tasks.alloc.unhandled := by
    change _ ∉ s.tasks.unhandled
    rw [h.clean]; intro bad; cases bad
  obtain ⟨e,result,post⟩ := DynamicStreams.delivery s.tasks.allocated clean supported early ()
  have jobs : e.queue = [((),r)] :=
    post.queue.trans (congrArg (fun q => q ++ [((),r)]) h.idle)
  let t : Batch := ⟨{e with queue := []},
    s.requests ++ [⟨s.tasks.fresh,.literal path,path,[]⟩]⟩
  refine ⟨t,?_,rfl,post.count,⟨rfl,post.quiet.trans h.clean⟩,post.result,?_⟩
  · unfold wait
    refine bind_some_iff.mpr ⟨_,DynamicActive.dispatched _ _ _,?_⟩
    refine bind_some_iff.mpr ⟨e,result,?_⟩
    rw [jobs]; rfl
  · intro i lt
    exact (post.keep i (Nat.ne_of_gt lt)).trans (s.tasks.alloc_preserves i lt)

def result (id : Nat) : Outcome := .fulfilled (.object id)

def load (s : Batch) (path : Text) (early : Bool) (id : Nat) : Option Batch := do
  let (t,.fulfilled (.object actual)) ← wait s path early (result id) | none
  guard (actual = id)
  return t

theorem Ready.object {s} (h : Ready s) (path : Text) (early : Bool) (id : Nat) :
    ∃ t, load s path early id = some t ∧ Advanced s t path (result id) := by
  obtain ⟨t,step,post⟩ := h.next path early (r := result id) rfl
  refine ⟨t,?_,post⟩
  unfold load
  refine bind_some_iff.mpr ⟨_,step,?_⟩
  change (guard (f := Option) (id = id) >>= fun _ => some t) = some t
  rw [show guard (f := Option) (id = id) = some () from by
    unfold guard; rw [ite_eq_left rfl]; rfl]
  rfl

end JsProof.Test262.DynamicAwaitLiteral
