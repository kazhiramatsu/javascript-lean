import FlowClassSpeciesEditStore
import FlowClassConcatRun

/-! Share the same methods for slice, splice and concat. Concat adds
    a separate spread symbol and the final result-length write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesEdits.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SpeciesScripts.SpeciesFlow (Code ResultCode)

def writes (k : Key) (v : V) : ChangeCode := fun i => EditScripts.EditFlow.writeAt i k v

def eraseAt (k : Key) : ChangeCode := fun i => EditScripts.EditFlow.deleteAt i k

def methods : Flow.EditSchedule.Methods State Empty Empty where
  base := {
    box := fun _ => .blocked "primitive receiver"
    get := SpeciesScripts.SpeciesFlow.load
    has := SpeciesScripts.SpeciesFlow.has
    convert := convert
  }
  allocate := SpeciesScripts.SpeciesFlow.allocate
  create := SpeciesScripts.SpeciesFlow.define
  put := fun i k v => mutate i (writes k v)
  erase := fun i k => mutate i (eraseAt k)

theorem models : Flow.EditSchedule.Models machine methods (edit SpeciesScripts.species) := by
  constructor
  · constructor
    · intro _ h a t
      rw [Flow.Linear.runs_iff]
      rfl
    · exact SpeciesScripts.SpeciesFlow.models.get
    · intro i k h a t
      rw [Flow.Linear.runs_iff,methods,SpeciesScripts.SpeciesFlow.has_effect]
      rfl
    · intro v h a t
      rw [Flow.Linear.runs_iff,methods,convert_effect]
      rfl
  · exact fun i n => Flow.SpeciesChoice.create_iff SpeciesScripts.SpeciesFlow.models i n
  · intro i n v h a t
    rw [Flow.Linear.runs_iff,methods,SpeciesScripts.SpeciesFlow.define_effect]
    rfl
  · intro i k v h a t
    rw [Flow.Linear.runs_iff,methods,mutate_effect
      (op := writes k v) (f := fun t j => EditScripts.put t j k v)
      (fun j u => EditScripts.EditFlow.write_effect j k v u)]
    rfl
  · intro i k h a t
    rw [Flow.Linear.runs_iff,methods,mutate_effect
      (op := eraseAt k) (f := fun t j => EditScripts.erase t j k)
      (fun j u => EditScripts.EditFlow.delete_effect j k u)]
    rfl

def concatMethods : Flow.ConcatSchedule.Methods State Empty Empty where
  range := ⟨methods,SpeciesScripts.SpeciesFlow.fresh,emit rangeError⟩
  symbol := ConcatScripts.ops.spreadSymbol
  isArray := SpeciesScripts.SpeciesFlow.brand

theorem concat_models :
    Flow.ConcatSchedule.Models machine concatMethods (concat SpeciesScripts.species) := by
  refine ⟨⟨models,SpeciesScripts.SpeciesFlow.models.fresh,?_⟩,rfl,
    SpeciesScripts.SpeciesFlow.models.isArray⟩
  intro h a t
  rw [Flow.Linear.runs_iff]
  rfl

def invoke (i : ObjectId) (args : List V) : Method → ResultCode V
  | .cut m => Flow.EditSchedule.invoke methods ⟨.cut m,.object i,args⟩ SpeciesScripts.budget
  | .concat => Flow.ConcatSchedule.invoke concatMethods .reserve (.object i) args SpeciesScripts.budget

theorem invoke_effect (i args method h) :
    effect (invoke i args method) h = SpeciesEdits.invoke SpeciesScripts.species h i args method := by
  cases method with
  | cut m =>
    exact Flow.Linear.effect_of_implements
      (Flow.EditSchedule.invoke_iff models ⟨.cut m,.object i,args⟩ SpeciesScripts.budget) h
  | concat =>
    exact Flow.Linear.effect_of_implements
      (Flow.ConcatSchedule.invoke_iff concat_models (.object i) args SpeciesScripts.budget) h

end JsProof.Test262.SpeciesEdits.EditFlow
