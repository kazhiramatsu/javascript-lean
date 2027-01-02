import FlowDataViewEvents
import FlowClassLineage
import FlowTypedSpeciesReturn
import FlowLinearOptional
import Test262TypedTransformSpecies

/-! The native constructor is callable and unbound in this projection.
Its prototype getter precedes a walk from the result's first parent. -/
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

def walk (id parent : Nat) : Code Memory (Objects.Completion Bool) :=
  (contains id parent).bind fun found => .done (.normal found)

theorem walk_effect (id parent : Nat) (h : Memory) :
    effect (walk id parent) h = Objects.HasInstance.ordinaryWalk h id parent := by
  rw [walk,sequence,contains_effect,Objects.HasInstance.ordinaryWalk]
  cases Objects.Lineage.contains h id parent <;> rfl

def inspect (id : Nat) : Objects.Completion V → Code Memory (Objects.Completion Bool)
  | .normal (.object parent) => walk id parent
  | .throwValue ex => .done (.throwValue ex)
  | _ => .done .typeError

def instanceOf (id : Nat) :=
  (get fire 2 proto (.object 2) 4).bind (inspect id)

theorem instance_effect (id : Nat) (h : Memory) :
    effect (instanceOf id) h = Objects.HasInstance.run ordinary h (.object 2) (.object id) := by
  rw [instanceOf,sequence,effect_of_implements (get_iff dispatches _ _ _ _)]
  change (Objects.get call h 2 proto (.object 2) 4 >>= _) =
    (Objects.get call h 2 proto (.object 2) 4 >>= Objects.HasInstance.next ordinary id)
  apply Flow.Linear.continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal x =>
    cases x with
    | object parent => exact walk_effect id parent t
    | _ => rfl
  | _ => rfl

theorem instance_iff {out : Objects.Completion Bool} :
    Trace (instanceOf id) h out t ↔ Objects.HasInstance.ResultOf ordinary h (.object 2) (.object id) (out,t) := by
  rw [Trace,Flow.Linear.trace_iff,instance_effect,Objects.HasInstance.run_iff]

end JsProof.Test262.TypedProjectionComposition
