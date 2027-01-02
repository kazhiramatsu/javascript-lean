import FlowTypedReplacementPlan

/-! A valueOf method can mutate the source, including its size.
The conversion guard can reject a call entirely, so the same
bridge covers partial methods and ordinary object dispatch. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReplacementComposition
open Objects (Heap)
open Values (Datum)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect sequence continue_eq effect_of_implements)
open Flow.TypedRanges (Port Models)
open TypedPrimitiveComposition (after after_effect)
open TypedTransferPlans (symbol)
variable {S : Type} {a : Flow.Coercion.Methods S Empty Empty}
  {ops : Objects.Conversion.Operations S}

def raw (m : Flow.Coercion.Methods S Empty Empty) (v : V) :
    Code (Heap S) (Objects.Completion Datum) :=
  (Flow.Coercion.run m symbol (some .number) v).bind fun
    | .normal (.primitive d) => .done (.normal d)
    | .normal (.symbol _) | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)
    | .normal (.object _) => .blocked "unconverted object"

theorem raw_effect (ok : Flow.Coercion.Models machine a ops) (v : V) (h : Heap S) :
    effect (raw a v) h = TypedPrimitive.raw ops symbol h v := by
  rw [raw,sequence,effect_of_implements (Flow.Coercion.run_iff ok _ _ _),TypedPrimitive.raw]
  apply continue_eq
  rintro ⟨answer,t⟩
  cases answer with
  | normal x => cases x <;> rfl
  | _ => rfl

def port (size : Heap S → Option Nat) (m : Flow.Coercion.Methods S Empty Empty)
    (big : Bool) : Port S where
  check := .read fun h => .done (size h)
  number v := after (raw m v) TypedTransferPlans.scalar
  scalar v := after (raw m v) (TypedRangeComposition.scalar big)

theorem models (ok : Flow.Coercion.Models machine a ops) (size : Heap S → Option Nat)
    (big : Bool) : Models (port size a big) (TypedRange.operations size ops big) :=
  ⟨fun _ => rfl,
    fun v h => after_effect (raw_effect ok v h) TypedTransferPlans.scalar_effect,
    fun v h => after_effect (raw_effect ok v h) (TypedRangeComposition.scalar_effect big)⟩

end JsProof.Test262.TypedReplacementComposition
