import JModelAccessorEdgeCapture
import FlowPropertiesState

/-! All callback choices on a data slot produce the very same heap.
The trial descriptor is restored before deletion, so the final object
is the original object with exactly that key erased. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AccessorEdge
open Objects (Heap ObjectId Object Descriptor Key Calls)
open Test262
open Test262.AccessorSurface
variable {s : Slot} {h t u : Heap Unit} {i j : ObjectId} {k : Key}
open Test262.PropertyComposition (Code Invocation probe probe_iff final_heap)
abbrev Hooks := Flow.Expansion (Heap Unit) Invocation Unit

def Executes (p : Code Unit) (h t : Heap Unit) := ∀ e : Hooks,
  Flow.VM.Trace e (Flow.VM.start p h) (Flow.VM.start (.done ()) t)

theorem executes {p : Code Unit} :
    Executes p h t ↔ ∀ e, Flow.Runs (Flow.plain e) p h () t := by
  constructor
  · intro ready e
    exact Flow.VM.execution_iff.mp (ready e)
  · intro ready e
    exact Flow.VM.execution_iff.mpr (ready e)

def Probing (h : Heap Unit) (i : ObjectId) (k : Key) (old choice : Objects.Value) (w : Bool) :=
  ∃ obj, h.node i = some obj ∧ obj.own k = some (.data old w false true) ∧
    (obj.erase k).own k = none ∧
    ∀ call, Executes (probe call i k old choice w) h (h.setNode i (obj.erase k))

theorem probing {old choice : Objects.Value} {w : Bool} :
    (∀ call, ∃ final, Properties.Probed call h i k old choice w final) ↔
      Probing h i k old choice w := by
  constructor
  · intro all
    obtain ⟨_,run⟩ := all IntrinsicPlans.refuse
    obtain ⟨obj,node,own,_⟩ := final_heap run
    refine ⟨obj,node,own,(Properties.delete_present node own rfl).2.2,?_⟩
    intro call e
    obtain ⟨_,check⟩ := all call
    obtain ⟨_,other,_,eq⟩ := final_heap check
    cases Option.some.inj (node.symm.trans other)
    cases eq
    exact Flow.VM.execution_iff.mpr (probe_iff.mpr check)
  · rintro ⟨obj,node,own,gone,every⟩ call
    exact ⟨_,probe_iff.mp (Flow.VM.execution_iff.mp (every call (fun _ => .done ())))⟩

def Metadata (s : Slot) (f : Test262.AccessorSurface.Field) :=
  ∃ h, Acquiring s h ∧ h.node 2 = some s.function ∧
    Probing h 2 f.key ((f.site s).original 2) (f.site s).trial false

theorem metadata {f : Test262.AccessorSurface.Field} : Tested s f ↔ Metadata s f := by
  constructor
  · rintro ⟨u,link,fn,steps⟩
    exact ⟨u,acquiring.mp link,fn,probing.mp steps⟩
  · rintro ⟨u,link,fn,steps⟩
    exact ⟨u,acquiring.mpr link,fn,probing.mpr steps⟩

end JsProof.JSCert.Registered.AccessorEdge
