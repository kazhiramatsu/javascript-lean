import FlowTypedArrayBrandStep
import Test262TypedArrayProperty

/-!
Resolve the base and callee with the same intrinsic identities as
the TypedArray invocation suite. Only successful reads count as
operands. A failed property access cannot become a literal value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayPropertyComposition
open Objects Flow.Linear TypedArrayProperties BuiltinProbe
open TypedArrayBrands (Store V Ref)
open TypedArrayBrandComposition (resolveRef reference_eq)
open DataViewFlow (Trace)
variable {h t u : Store} {p : Place} {e : Expectation} {pr : TypedArrayProperties.Program}
  {xs ys : List Setup} {strict : Bool}


def read (target : Ref) : Code Store V :=
  (resolveRef target).bind fun pair =>
    match pair.1 with
    | .returned v => .done v
    | .fail _ => .blocked "unexpected error resolving property"

theorem read_eq (r : Ref) (h : Store) :
    effect (read r) h = do return (← readRef h r,h) := by
  rw [read,Flow.Linear.sequence,reference_eq,readRef]
  cases r.get h with
  | none => rfl
  | some pair => obtain ⟨result,base⟩ := pair; cases result <;> rfl

def operand : Operand → Code Store V
  | .literal s => fetch s.eval fun v => .done (.primitive v)
  | .read r => read r
  | .metadata r key => (read r).bind fun target =>
      .read fun h => fetch (TypedArrayBrands.property h target (.named key)) fun response =>
        match response with
        | .returned v => .done v
        | .fail _ => .blocked "unexpected error accessing metadata"
  | .typeOf r => (read r).bind fun v =>
      .read fun h => .done (TypedArrayBrands.string (TypedArrayBrands.typeName h v))
  | .arrayToString => fetch (TypedArrayBrands.resolve .prototype "toString") fun entry =>
      .done (.object entry.id)

theorem operand_eq (x : Operand) (h : Store) :
    effect (operand x) h = do return (← x.eval h,h) := by
  cases x with
  | read r => exact read_eq r h
  | literal s => rw [operand,Operand.eval]; cases s.eval <;> rfl
  | arrayToString =>
    rw [operand,Operand.eval]
    cases TypedArrayBrands.resolve .prototype "toString" <;> rfl
  | typeOf r =>
    rw [operand,Flow.Linear.sequence,read_eq,Operand.eval]
    cases readRef h r <;> rfl
  | metadata r key =>
    rw [operand,Flow.Linear.sequence,read_eq,Operand.eval]
    cases readRef h r with
    | none => rfl
    | some v =>
      dsimp only [Bind.bind,pure,Option.bind,effect]
      cases TypedArrayBrands.property h v (.named key) with
      | none => rfl
      | some response => cases response <;> rfl

end JsProof.Test262.TypedArrayPropertyComposition
