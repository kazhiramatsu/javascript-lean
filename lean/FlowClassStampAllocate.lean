import FlowClassStampWorld

/-! Separate allocations for the optional trap, the handler, and the proxy.
    These allocations leave all existing private slots unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

variable {w t : World} {id : ObjectId}

def allocate (o : Object) : Task ObjectId :=
  .read fun w =>
    let (id,h) := w.heap.allocate o
    .write {w with heap := h} (.done id)

theorem allocate_bind {o : Object} {α : Type} {k : ObjectId → Task α} {v : α} :
    Runs machine ((allocate o).bind k) w v t ↔
      Runs machine (k (w.heap.allocate o).1) {w with heap := (w.heap.allocate o).2} v t := by
  rw [allocate,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    rw [Runs.read_iff,Runs.write_iff] at first
    cases first
    exact rest
  · exact fun more => ⟨_,_,.read (.write .done),more⟩

def makeHandler (logging : Bool) : Task ObjectId :=
  if logging then
    (allocate {}).bind fun fid => allocate {properties := [(getKey,.fresh (.object fid))]}
  else allocate {}

def createProxy (target : ObjectId) (logging : Bool) : Task ObjectId :=
  (makeHandler logging).bind fun handler =>
  (allocate {}).bind fun proxy =>
  .read fun w =>
  .write {w with routes := (proxy,⟨target,handler⟩)::w.routes} (.done proxy)

theorem createProxy_iff {target : ObjectId} {logging : Bool} :
    Runs machine (createProxy target logging) w id t ↔
      Stamp.createProxy w target logging = (id,t) := by
  rw [createProxy,Runs.bind_iff,makeHandler]
  cases logging with
  | true =>
    rw [ite_eq_left rfl]
    constructor
    · rintro ⟨_,_,first,rest⟩
      rw [allocate_bind,allocate,Runs.read_iff,Runs.write_iff] at first
      cases first
      rw [allocate_bind,Runs.read_iff,Runs.write_iff] at rest
      cases rest
      rfl
    · intro ok
      cases ok
      exact ⟨_,_,allocate_bind.mpr (.read (.write .done)),allocate_bind.mpr
        (.read (.write .done))⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    constructor
    · rintro ⟨_,_,first,rest⟩
      rw [allocate,Runs.read_iff,Runs.write_iff] at first
      cases first
      rw [allocate_bind,Runs.read_iff,Runs.write_iff] at rest
      cases rest
      rfl
    · intro ok
      cases ok
      exact ⟨_,_,.read (.write .done),allocate_bind.mpr (.read (.write .done))⟩

theorem retains_slots {target : ObjectId} {logging : Bool}
    (run : Runs machine (createProxy target logging) w id t) (a : Address) :
    findSlot t.heap a = findSlot w.heap a := by
  have keep := private_lookup_unchanged w target logging a
  rw [createProxy_iff.mp run] at keep
  exact keep

end JsProof.Test262.Classes.StampFlow
