import Test262ArgumentParamShadowScope

/-! The identifier and call observations use two different environment chains. The strict equality operator does not coerce an object when compared with a primitive. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentParamShadow
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ParameterScope (Closure Region Chain parameters variables)

inductive Operand where
  | localVar | arrow | numeric (n : Nat) | boolean (b : Bool) | voidZero
  deriving Lean.ToExpr

def Operand.val (i : ObjectId) (v : V) : Operand → V
  | .localVar => v
  | .arrow => .object i
  | .numeric n => num n
  | .boolean b => flag b
  | .voidZero => .undef

inductive Evaluates (s : Activation) : Operand → V → Prop where
  | localRead (binding : Resolution s "arguments" variables .variable (.value v))
      (read : load s = some v) : Evaluates s .localVar v
  | call (binding : Resolution s "h" variables .parameter (.arrow fn))
      (capture : Resolution s fn.name fn.outer .parameter (.value v))
      (result : invoke s = some v) : Evaluates s .arrow v
  | numeric : Evaluates s (.numeric n) (num n)
  | boolean : Evaluates s (.boolean b) (flag b)
  | voidZero : Evaluates s .voidZero .undef

theorem evaluated (i : ObjectId) (v : V) (x : Operand) :
    Evaluates (scope i v) x (x.val i v) := by
  obtain ⟨here,fn,capture⟩ := lexical i v
  obtain ⟨read,ret⟩ := returned i v
  cases x with
  | localVar => exact .localRead here read
  | arrow => exact .call fn capture ret
  | numeric => exact .numeric
  | boolean => exact .boolean
  | voidZero => exact .voidZero

def equal : V → V → Bool
  | .primitive a,.primitive b => Harness.strict a b
  | .object i,.object j | .symbol i,.symbol j => decide (i = j)
  | _,_ => false

theorem initial_equal (id : ObjectId) :
    equal (Operand.localVar.val id (.object id)) (Operand.arrow.val id (.object id)) = true :=
  decide_eq_true rfl

theorem changed (id : ObjectId) (p : Datum) :
    equal (Operand.localVar.val id (.primitive p)) (Operand.arrow.val id (.primitive p)) = false := rfl

inductive Actual where
  | single (x : Operand)
  | strict (x y : Operand)
  deriving Lean.ToExpr

def Actual.val (i : ObjectId) (v : V) : Actual → V
  | .single x => x.val i v
  | .strict x y => flag (equal (x.val i v) (y.val i v))

inductive Obtained (s : Activation) : Actual → V → Prop where
  | single : Evaluates s x v → Obtained s (.single x) v
  | strict : Evaluates s x v → Evaluates s y w → Obtained s (.strict x y) (flag (equal v w))

theorem obtained (i : ObjectId) (v : V) (x : Actual) :
    Obtained (scope i v) x (x.val i v) := by
  cases x with
  | single x => exact .single (evaluated i v x)
  | strict x y => exact .strict (evaluated i v x) (evaluated i v y)

end JsProof.Test262.ArgumentParamShadow
