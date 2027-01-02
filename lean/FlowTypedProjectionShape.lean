import FlowTypedProjectionInstance
import FlowClassOrdinarySet

/-! Shared constructor projections for new typed views, map and
filter. Selecting the constructor logs one species getter call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedProjectionComposition
open TypedTransform.Projection
open TypedSpecies (Memory resultId selection call)
open TypedSpeciesComposition (fire dispatches)
open Flow.Linear (Code effect machine sequence effect_of_implements)
open Flow.OrdinaryAccess (get get_iff set set_iff)
open Flow.PrototypeGraph (contains contains_effect objectGet object_effect)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
variable {h t : Memory} {id : Nat}
open Objects.SpeciesConstructor (ctorKey)
open Flow.SpeciesSelection (select select_iff)

def Identifies (h : Memory) (id : Nat) :=
  Trace (get fire id ctorKey (.object id) 4) h (.normal (.object 2)) h

theorem identifies_iff :
    Identifies h id ↔ Objects.Get call h id ctorKey (.object id) 4 (.normal (.object 2),h) := by
  rw [Identifies,Trace,Flow.VM.execution_iff,get_iff dispatches,Objects.get_iff]

def Parents (h : Memory) :=
  ∀ r, Trace (objectGet r (.object resultId)) h (.normal (.object 1)) h ∧
    Trace (objectGet r (.object 0)) h (.normal (.object 1)) h

theorem parents_iff : Parents h ↔ ∀ r,
    Objects.Lineage.objectGet r h (.object resultId) = some (.normal (.object 1),h) ∧
    Objects.Lineage.objectGet r h (.object 0) = some (.normal (.object 1),h) := by
  apply forall_congr'
  intro r
  rw [Trace,Trace,Flow.Linear.trace_iff,Flow.Linear.trace_iff,object_effect,object_effect]

def Choose (h t : Memory) := Trace (select selection fire 0) h (.normal 2) t

theorem choose_iff : Choose h t ↔ Objects.SpeciesConstructor.Selected selection h 0 (.normal 2,t) := by
  rw [Choose,Trace,Flow.VM.execution_iff,select_iff (ops:=selection) dispatches,
    Objects.SpeciesConstructor.run_iff]

structure Checked (h t : Memory) : Prop where
  selected : Choose h t
  events : t.extra.calls = [⟨15,.object 2,[]⟩]
  src : Identifies t 0
  dst : Identifies t resultId
  instanceOf : Trace (instanceOf resultId) t (.normal true) t
  parents : Parents t

def Write (h : Memory) (key : Objects.Key) (v : V) (t : Memory) :=
  Trace (set fire 0 key v (.object 0) 4) h (.normal true) t

theorem write_iff {key : Objects.Key} {v : V} :
    Write h key v t ↔ Objects.Set call h 0 key v (.object 0) 4 (.normal true,t) := by
  rw [Write,Trace,Flow.VM.execution_iff,set_iff dispatches,Objects.set_iff]

end JsProof.Test262.TypedProjectionComposition
