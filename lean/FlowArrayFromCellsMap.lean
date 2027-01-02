import FlowArrayFromCellsSpecies
import FlowClassSearchAccess
import FlowClassCallbackHookProgram

/-! Array.prototype.map uses indexed data lookup, HasProperty, callable
validation and species creation on the current heap. Only the fixed
callback returns a constant. Keep the exact budget and receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCellsComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate)
open Flow (Runs)
open Objects (ObjectId Key Calls)
open Values (Datum)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells
open GeneratorMeta (V key)
variable {p : IteratorCells.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum} {ys : Elements}

open SearchScripts.SearchFlow (has has_effect)

def offset : V → Code Memory (Objects.Completion Objects.ArraySearch.Offset)
  | .primitive (.number n) => .done (.normal (Objects.ArraySearch.truncate n))
  | _ => .blocked "unsupported length"

def mapping (v : Datum) : Flow.Callback.Replacement.Methods IteratorCells.State where
  base := ⟨Flow.ObjectWrapper.wrap wrappers,Flow.TypedSequence.get (hooks invoke),has,offset⟩
  invoke c := insist (decide (c.callback = .object Id.mapFn)) (.done (.normal (.primitive v)))
  allocate := speciesCreate
  create := Flow.FromPlan.arrayDefine

theorem mapping_ok (v : Datum) : Flow.Callback.Replacement.Models (mapping v) (callback v) where
  base := by
    constructor
    · intro x h a t
      rw [Flow.Linear.runs_iff,mapping,Flow.ObjectWrapper.wrap_effect]
      rfl
    · intro i k h a t
      rw [Flow.Linear.runs_iff,mapping,Flow.TypedSequence.get_effect]
      rfl
    · intro i k h a t
      rw [Flow.Linear.runs_iff,mapping,has_effect]
      rfl
    · intro x h a t
      rw [Flow.Linear.runs_iff]
      cases x with
      | primitive d => cases d <;> rfl
      | _ => rfl
  invoke c := by
    intro h a t
    rw [Flow.Linear.runs_iff,mapping,Flow.Linear.test]
    rfl
  allocate := Flow.SpeciesChoice.create_iff methods_ok
  create i k x := by
    intro h a t
    rw [Flow.Linear.runs_iff,mapping,Flow.FromPlan.array_define]
    rfl

def map (i : ObjectId) (v : Datum) : Code Memory ObjectId :=
  Flow.FromPlan.object (Flow.Callback.Replacement.invoke (mapping v) (callback v) (request i) 10)

theorem map_iff : Runs machine (map i v) h j t ↔ applyMap h i v = some (j,t) := by
  rw [map,Flow.FromPlan.object_iff,
    Flow.Callback.Replacement.invoke_iff (mapping_ok v) (request i) 10,applyMap]
  constructor
  · intro ran
    dsimp only at ran
    rw [ran]
    rfl
  · intro ran
    obtain ⟨⟨answer,mid⟩,did,done⟩ := Objects.Assign.bind_some_iff.mp ran
    cases answer with
    | normal x =>
      cases x <;> cases done
      exact did
    | _ => cases done

end JsProof.Test262.IteratorCellsComposition
