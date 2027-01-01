import FlowLookup
import ObjectExoticPrimitive

/-!
ECMA-262 §§7.1.1, 7.1.19 and 13.15.3. The two ordinary methods
are read one at a time. Even a rejected object result can change
the second lookup. The exotic hook instead gets one hint argument
and an object result immediately raises TypeError.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow
namespace SourceConversion
open Objects.Conversion (Hint candidate)
open Objects.Conversion.Exotic (absent argument)

def callable (m : Module) (h : Heap) : Val → Bool
  | .object i => (Module.callableIn m h i).isSome
  | _ => false

def attempt (m : Module) (i : Nat) (k : Key) : Action (Option Val) :=
  Act.bind (Act.readAt m i k) fun method =>
    .read fun s =>
      if callable m s.heap method then
        Act.bind (Act.invoke method (.object i) []) fun v => Act.pure (candidate v)
      else Act.pure none

def finish : Option Val → Action Val
  | some v => Act.pure v
  | none => Act.stop .typeError

def ordinary (m : Module) (i : Nat) (hint : Hint) : Action Val :=
  Act.bind (attempt m i hint.first) fun
    | some v => Act.pure v
    | none => Act.bind (attempt m i hint.second) finish

def exotic (m : Module) (i : Nat) (hint : Option Hint) (method : Val) : Action Val :=
  if absent method then ordinary m i (hint.getD .number)
  else .read fun s =>
    if callable m s.heap method then
      Act.bind (Act.invoke method (.object i) [argument hint]) fun v => finish (candidate v)
    else Act.stop .typeError

def primitive (m : Module) (hint : Option Hint) : Val → Action Val
  | .object i => Act.bind (Act.readAt m i primitiveKey) (exotic m i hint)
  | v => Act.pure v

def numberOf (m : Module) (x : Val) : Action Val :=
  match numericValue x with
  | some c => .done c
  | none =>
    Act.bind (primitive m (some .number) x) fun v =>
      Act.lift "numeric conversion" (numericValue v)

def unaryOp (m : Module) (op : Unary) (x : Val) : Action Val :=
  match primitiveUnary op x with
  | some c => .done c
  | none =>
    Act.bind (primitive m (some .number) x) fun v =>
      Act.lift "unary conversion" (primitiveUnary op v)

/-- Relational comparisons and addition perform both ToPrimitive calls
before numeric conversion. Numeric arithmetic, including powers and bit operations,
must complete ToNumeric on the left before touching the right. -/
def operands (m : Module) (op : Binary) : Val → Action Val :=
  match op with
  | .add | .loose _ => primitive m none
  | .lt | .gt | .le | .ge => primitive m (some .number)
  | .sub | .mul | .div | .rem | .exp
  | .shl | .shr | .ushr | .band | .bxor | .bor => numberOf m
  | .eq | .ne | .orOp | .andOp | .coalesce => Act.pure

def binaryOp (m : Module) (op : Binary) (x y : Val) : Action Val :=
  match primitiveBinary op x y with
  | some c => .done c
  | none =>
    Act.bind (operands m op x) fun a =>
    Act.bind (operands m op y) fun b =>
      Act.lift "binary conversion" (primitiveBinary op a b)

end SourceConversion

def Act.toKey (m : Module) (value : Val) : Action Key :=
  match propertyKey value with
  | some k => Act.pure k
  | none =>
    Act.bind (SourceConversion.primitive m (some .string) value) fun v =>
      match propertyKey v with
      | some k => Act.pure k
      | none => .blocked "computed field conversion"

end JsProof.Flow
