import JModelProxyInspectExecution
import Test262ProxyInspect

/-! The helper mode and each parsed action are retained. Any chosen
action can be replaced by its phase witnesses between its two traces. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.InspectTarget
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Properties (Fields)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements insist fetch)
open Flow.Linear.Commands (receipt exact_run)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num key)
open Test262.ProxyForward (inert trapId targetId handlerId otherId links)
open Test262.ProxyUpdate (Memory)
open Test262.ProxyInspect (Section Model Action Expect Probe ops access Support)
open ProxyTransit (V Code named successes)
open ProxyCommit (Methods Models Stage stage Command expect EndpointAt)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {k : Key} {a : Action}
  {m : Model} {id : ObjectId} {want : Expect} {xs ys : List Action}

theorem occurrence :
    Walk (action s) h (xs ++ a :: ys) t ↔
      ∃ u v, Walk (action s) h xs u ∧ Witness s u a v ∧ Walk (action s) v ys t := by
  rw [TransferVM.splice]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_left fun _ => witness

def Completed (s : Section) := ∃ t,
  Walk (action s) s.initial s.actions t ∧
  ∀ xs a ys, s.actions = xs ++ a :: ys →
    ∃ u v, Walk (action s) s.initial xs u ∧ Witness s u a v ∧ Walk (action s) v ys t

theorem completed (s : Section) :
    Test262.ProxyInspect.Trace s s.initial s.actions ↔ Completed s := by
  rw [started]
  constructor
  · rintro ⟨t,tr⟩
    exact ⟨t,tr,fun _ _ _ eq => occurrence.mp (eq ▸ tr)⟩
  · exact fun ⟨t,tr,_⟩ => ⟨t,tr⟩

def Checked (support : Support) (p : Test262.ProxyInspect.Program) :=
  Test262.ProxyInspect.uses support p = true ∧ ∀ s ∈ p, Completed s

theorem checked (support p) : Test262.ProxyInspect.Passed support p ↔ Checked support p :=
  ⟨fun h => ⟨h.1,fun s hs => (completed s).mp (h.2 s hs)⟩,
   fun h => ⟨h.1,fun s hs => (completed s).mpr (h.2 s hs)⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W}
    {src : String} {strict : Bool} {support : Support} :
    Test262.ProxyInspect.Pass support strict src ↔ Accepted sys first Test262.ProxyInspect.lexAll
      Test262.ProxyInspect.parse strict src (Checked support) :=
  Series.file (checked support)

end JsProof.JSCert.Registered.InspectTarget
