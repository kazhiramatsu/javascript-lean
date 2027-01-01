import FlowBinaryArithmetic

/-!
Abstract equality can coerce at most one object. Two object references
compare by identity, and a null or undefined primitive paired with an
object requires no method call. Strict equality never converts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {invert : Bool} {out : Objects.Completion V}

def finishEqual (invert : Bool) (x y : V) : ObjectStep V :=
  Flow.ObjectEffect.lift fun s => finishEq s invert x y

def equalPlan (invert : Bool) (x y : V) : ObjectStep V :=
  match x,y with
  | .object i,.object j => .done (.normal (flag (decide (i = j) != invert)))
  | .object _,.primitive .null | .object _,.primitive .undef
  | .primitive .null,.object _ | .primitive .undef,.object _ => .done (.normal (flag invert))
  | .object _,v => Flow.ObjectEffect.next (toPrimitive none x) fun a => finishEqual invert a v
  | v,.object _ => Flow.ObjectEffect.next (toPrimitive none y) fun b => finishEqual invert v b
  | a,b => finishEqual invert a b

theorem finish_matches (invert : Bool) (x y : V) :
    Implements sys (finishEqual invert x y) (fun h => finishEq h invert x y) :=
  Flow.ObjectEffect.atomic _

theorem equal_matches (invert : Bool) (x y : V) :
    Implements sys (equalPlan invert x y) (fun h => loose h invert x y) := by
  intro h out t
  have left (i : ObjectId) (v : V) :
      Flow.Runs sys (Flow.ObjectEffect.next (toPrimitive none (.object i))
        (fun a => finishEqual invert a v)) h out t ↔
      Compound.chain (coerce h none (.object i)) (fun a h => finishEq h invert a v) = some (out,t) :=
    Flow.ObjectEffect.chain (coercion none (.object i)) (fun a => finish_matches invert a v)
  have right (v : V) (i : ObjectId) :
      Flow.Runs sys (Flow.ObjectEffect.next (toPrimitive none (.object i))
        (fun b => finishEqual invert v b)) h out t ↔
      Compound.chain (coerce h none (.object i)) (fun b h => finishEq h invert v b) = some (out,t) :=
    Flow.ObjectEffect.chain (coercion none (.object i)) (fun b => finish_matches invert v b)
  cases x with
  | object i =>
    cases y with
    | object j => exact Implements.done _
    | symbol j => exact left i (.symbol j)
    | primitive d => cases d <;> first | exact Implements.done _ | exact left i _
  | primitive d =>
    cases y with
    | object j => cases d <;> first | exact Implements.done _ | exact right _ j
    | _ => cases d <;> exact finish_matches _ _ _
  | symbol i =>
    cases y with
    | object j => exact right (.symbol i) j
    | _ => exact finish_matches _ _ _

theorem equality_iff :
    Flow.Runs sys (equalPlan invert x y) h out t ↔ loose h invert x y = some (out,t) :=
  equal_matches invert x y

def applyPlan : Operator → V → V → Term
  | .numeric op,x,y => calculatePlan op x y
  | .order cmp,x,y => fromObject (asFlag (comparison cmp x y))
  | .equal false inv,x,y => fromObject (equalPlan inv x y)
  | .equal true inv,x,y => value (flag (ObjectBox.strict x y != inv))
  | .sequence,_,y => value y
  | .set,_,_ | .and,_,_ | .or,_,_ => .blocked "operator requires unevaluated operands"

theorem apply_matches (op : Operator) (x y : V) :
    Implements sys (applyPlan op x y) (applyValues op x y) := by
  cases op with
  | numeric op => exact calculate_matches op x y
  | order cmp => exact order_matches cmp x y
  | equal strict inv =>
    cases strict with
    | false => exact object_matches (equal_matches inv x y)
    | true => exact value_matches _
  | sequence => exact value_matches _
  | _ => exact Implements.blocked _

end JsProof.Test262.BinaryComposition
