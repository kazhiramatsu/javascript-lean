import FlowResizeCoercion
import FlowTypedRangeHooks

/-! The same valueOf hook may appear at any argument position.
The range VM reuses its updated heap for subsequent conversions and checks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeRanges
open IteratorSearch (Edit)
open IteratorResizeCallback (Memory)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open TypedPrimitiveComposition (after after_effect)
open Objects.TypedArrays.Ranges (Request)
open Flow.TypedRanges (Port Models Command)
variable {a : Edit} {big : Bool} {h t : Memory} {q : Request}
  {capacity : Memory → Option Nat} {out : Objects.Completion Command}

def primitive (a : Edit) (v : V) : Code Memory (Objects.Completion Values.Datum) :=
  (ResizeAt.primitive a v).bind fun
    | .normal (.primitive x) => .done (.normal x)
    | .normal (.symbol _) | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)
    | .normal (.object _) => .blocked "non-primitive conversion"

theorem primitive_eq (a : Edit) (v : V) (h : Memory) :
    effect (primitive a v) h =
    TypedPrimitive.raw a.methods Symbols.Constant.toPrimitive.id h v := by
  rw [primitive,Flow.Linear.sequence,ResizeAt.primitive,Flow.Linear.effect_of_implements
    (Flow.Coercion.run_iff (ResizeAt.models a) _ _ v),TypedPrimitive.raw]
  apply Flow.Linear.continue_eq
  rintro ⟨r,_⟩
  cases r with
  | normal x => cases x <;> rfl
  | _ => rfl

def port (capacity : Memory → Option Nat) (a : Edit) (big : Bool) :
    Port IteratorResizeCallback.State where
  check := .read fun h => .done (capacity h)
  number v := after (primitive a v) TypedTransferPlans.scalar
  scalar v := after (primitive a v) (TypedRangeComposition.scalar big)

theorem models (size : Memory → Option Nat) (a : Edit) (big : Bool) :
    Models (port size a big) (TypedRange.operations size a.methods big) :=
  ⟨fun _ => rfl,
   fun v h => after_effect (primitive_eq a v h) TypedTransferPlans.scalar_effect,
   fun v h => after_effect (primitive_eq a v h) (TypedRangeComposition.scalar_effect big)⟩

def prepare (capacity : Memory → Option Nat) (a : Edit) (big : Bool) (q : Request) :=
  Flow.TypedRanges.prepare (port capacity a big) q

theorem prepare_iff :
    Trace (prepare capacity a big q) h out t ↔
    Objects.TypedArrays.Ranges.Runs (TypedRange.operations capacity a.methods big) h q (out,t) :=
  Flow.TypedRanges.prepare_iff (models capacity a big)

end JsProof.Test262.ResizeRanges
