import FlowLinearFetch
import ObjectTypedIteration

/-! A request resolves the next method, advances the view cursor, then
publishes its new heap. Keep both the state before lookup and the state
after lookup in the event so that an effectful read cannot pass for an
inert read. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedIteration
open Objects (ObjectId Heap)
open Objects.Iteration.Indexed (Layout Cells World Answer viewNext)
open Objects.TypedArrays (Witness)
open Objects.TypedArrays.Iter (Row Delivered)
open Linear (Code machine fetch)
variable {S A : Type}

structure Tick (S A : Type) where
  before : World S
  lookup : A × Heap S
  reply : Answer S

structure Driver (S A : Type) where
  access : Heap S → Option (A × Heap S)
  method : A
  layout : Layout
  view : Witness
  cells : Cells

def request (d : Driver S A) : Code (World S) (Tick S A) :=
  .read fun s => fetch (d.access s.heap) fun read =>
    let w := {s with heap := read.2}
    .write w <| fetch (viewNext d.layout d.view d.cells w) fun
      | .normal out => .write out.2 (.done ⟨s,read,out⟩)
      | _ => .blocked "abrupt iterator step"

variable {d : Driver S A} {s t : World S} {log : Tick S A}

theorem request_iff :
    (Runs machine (request d) s log t ∧ log.lookup = (d.method,log.before.heap)) ↔
    ∃ out, d.access s.heap = some (d.method,s.heap) ∧
      viewNext d.layout d.view d.cells s = some (.normal out) ∧
      log = ⟨s,(d.method,s.heap),out⟩ ∧ t = out.2 := by
  rw [request,Runs.read_iff,Linear.fetch_runs]
  constructor
  · rintro ⟨⟨read,seen,run⟩,valid⟩
    rw [Runs.write_iff,Linear.fetch_runs] at run
    obtain ⟨ans,step,done⟩ := run
    cases ans with
    | normal out =>
      rw [Runs.write_iff,Runs.done_iff] at done
      obtain ⟨rfl,rfl⟩ := done
      change read = (d.method,s.heap) at valid
      cases valid
      exact ⟨out,seen,step,rfl,rfl⟩
    | _ => cases done
  · rintro ⟨out,read,step,rfl,rfl⟩
    refine ⟨⟨_,read,?_⟩,rfl⟩
    rw [Runs.write_iff,Linear.fetch_runs]
    exact ⟨_,step,.write .done⟩

end JsProof.Flow.TypedIteration
