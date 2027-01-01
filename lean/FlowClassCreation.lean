import FlowClassDescriptorCommit
import ObjectCreate

/-! Allocate first, then enter the two-phase descriptor protocol.
    The supplied source identity must already exist before allocation.
    A malformed key list cannot drive the compiled method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.DescriptorEffect
open Objects (Heap Key ObjectId Descriptor Found)
open Objects.Properties (Field Fields Hooks Entries)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code next chain)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
  {hooks : Hooks S} {fire : Dispatcher S Q R}

def create (hooks : Hooks S) (fire : Dispatcher S Q R) (parent : Option ObjectId)
    (source : Option ObjectId) : Code S Q R Objects.Value :=
  .read fun h =>
  .write (Objects.Creation.start h parent) <|
  match source with
  | none => .done (.normal (.object h.nodes.length))
  | some src =>
    match h.node src with
    | none => .blocked "unknown properties argument"
    | some o =>
      if o.ownKeys.Nodup then
        .read fun t => defineMany hooks fire t.nodes.length h.nodes.length src
      else .blocked "duplicate ordinary keys"

theorem create_iff (ok : Dispatches sys fire hooks.call) (parent source) :
    Implements sys (create hooks fire parent source)
      (fun h => Objects.Creation.run hooks h parent source) := by
  intro h out t
  rw [create,Runs.read_iff,Runs.write_iff]
  cases source with
  | none => rw [Runs.done_iff]; exact (Option.some.injEq .. |>.trans (Prod.mk.injEq ..)).symm.to_iff
  | some src =>
    dsimp only [Objects.Creation.run]
    cases h.node src with
    | none => exact Implements.blocked _
    | some o =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      by_cases good : o.ownKeys.Nodup
      · rw [ite_eq_left good,ite_eq_left good,Runs.read_iff]
        exact many_iff ok _ _ src
      · rw [ite_eq_right good,ite_eq_right good]
        exact Implements.blocked _

theorem created {e : Expansion (Heap S) Q R} (ok : Dispatches (plain e) fire hooks.call)
    {parent source h out t} :
    VM.Trace e (VM.start (create hooks fire parent source) h)
      (VM.start (.done out) t) ↔ Objects.Creation.Creates hooks h parent source (out,t) :=
  VM.execution_iff.trans ((create_iff ok parent source).trans Objects.Creation.run_iff)

theorem creation_frame {e : Expansion (Heap S) Q R} (ok : Dispatches (plain e) fire hooks.call)
    (stable : Objects.Creation.Stable hooks) {parent source h out t}
    (trace : VM.Trace e (VM.start (create hooks fire parent source) h)
      (VM.start (.done out) t)) :
    Objects.Creation.Result h parent (out,t) :=
  ((created ok).mp trace).result stable

end JsProof.Flow.DescriptorEffect
