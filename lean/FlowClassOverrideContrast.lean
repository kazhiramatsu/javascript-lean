import FlowClassOverrideSetup
import FlowClassExtendsReject

/-! Contrast DefineMethod and ordinary Set from the same pre-install
    heap. Set calls the inherited setter and throws the freshly created
    error. The actual method installation succeeds on that receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassOverride.OverrideFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassBuild.BuildFlow (generated generated_effect generated_shape extendsClass extends_effect)
open ClassDefault.DefaultFlow (field field_effect)

def assign (s : Site) (target : Target) (msg : Values.Text) : Code (Objects.Completion Bool) :=
  let id := target.owner s.cls
  .read fun h =>
    Flow.OrdinaryAccess.set (ClassExtends.ExtendsFlow.poison msg) id
      (key target.name) (.object s.fn) (.object id) h.nodes.length

open Flow.VM (Trace start)
open Flow.Linear (expansion)

theorem contrast {s target t msg} (actual : Named s target t msg)
    (setter : target ≠ .valueOf) :
    Trace expansion (start (install target s) s.heap) (start (.done ()) t) ∧
    ∃ err u,
      Trace expansion (start (assign s target msg) s.heap) (start (.done (.throwValue err)) u) ∧
      Trace expansion (start (ClassExtends.ExtendsFlow.poison msg s.base.setter
        (.object (target.owner s.cls)) [.object s.fn]) s.heap) (start (.done (.throwValue err)) u) := by
  obtain ⟨_,_,defined,other⟩ := actual
  obtain ⟨err,u,call,set⟩ := other setter
  have ok := ClassExtends.ExtendsFlow.poison_iff msg
  refine ⟨Flow.VM.execution_iff.mpr (ClassBuild.BuildFlow.defined.mpr defined),err,u,?_,?_⟩
  · rw [Flow.VM.execution_iff,assign,Flow.Runs.read_iff]
    exact (Flow.OrdinaryAccess.set_iff ok ..).mpr (Objects.set_iff.mp set)
  · rw [Flow.VM.execution_iff]
    exact (ok ..).mpr (congrArg some call)

theorem setup_iff {target s t msg} :
    Trace expansion (start (setup target) SuperErrors.initial) (start (.done s) t) ↔
      Named s target t msg := by
  rw [Flow.Linear.trace_iff,setup_effect,ClassOverride.setup_iff]

end JsProof.Test262.ClassOverride.OverrideFlow
