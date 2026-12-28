import Test262FunctionAccessLookup
import ObjectDefineOwn

/-! In an accessor wrapper the zero-argument call to the protected
function happens only after installing the property and invoking the
accessor with the correct this value. The accessor's abrupt completion
propagates through either operation, with no write to the receiver. -/

set_option backward.match.sparseCases false
namespace JsProof.Test262.StrictCaller
open Objects
open Objects.Properties

inductive Operation where
  | read
  | write (argument : Nat)
  deriving Repr, Lean.ToExpr

def Operation.value (n : Nat) : Objects.Value :=
  .primitive (.number (.ofNat n))

def Operation.arguments : Operation → List Objects.Value
  | .read => []
  | .write n => [value n]

def Operation.fields (literal : Bool) : Operation → Fields
  | .read =>
    { getter := some (some 1), enumerable := if literal then some true else none,
      configurable := if literal then some true else none}
  | .write _ =>
    { setter := some (some 1), enumerable := if literal then some true else none,
      configurable := if literal then some true else none}

def Operation.descriptor (literal : Bool) : Operation → Descriptor
  | .read => .accessor (some 1) none literal literal
  | .write _ => .accessor none (some 1) literal literal

def installed (k : Key) (literal : Bool) (op : Operation) : Object :=
  ({} : Object).put k (Operation.descriptor literal op)

theorem install_ok (k : Key) (literal : Bool) (op : Operation) :
    Applied {} k (Operation.fields literal op) (installed k literal op) := by
  apply define_iff.mp
  cases literal <;> cases op <;> rfl

-- The following disjoint heap projects the receiver and the callable.
-- The only action of the latter before exit is a call to the leaf.
def base (k : Key) (literal : Bool) (op : Operation) : Heap FunctionAccess.Log :=
  ⟨[installed k literal op,{}],[]⟩

def after (k : Key) (literal : Bool) (op : Operation) : Heap FunctionAccess.Log :=
  {(base k literal op) with extra := [(1,.object 0,op.arguments)]}

def Dispatch (k : Key) (literal : Bool) (op : Operation) : Prop :=
  Applied {} k (Operation.fields literal op) (installed k literal op) ∧
  (after k literal op).nodes = (base k literal op).nodes ∧
  match op with
  | .read =>
    Get FunctionAccess.invoke (base k literal .read) 0 k (.object 0) 1
      (.typeError,after k literal .read)
  | .write n =>
    Set FunctionAccess.invoke (base k literal (.write n)) 0 k
      (Operation.value n) (.object 0) 1 (.typeError,after k literal (.write n))

theorem dispatched (k : Key) (literal : Bool) (op : Operation) :
    Dispatch k literal op := by
  refine ⟨install_ok ..,rfl,?_⟩
  cases op with
  | read => exact ⟨_,.own rfl (Object.own_put ..),.getter⟩
  | write n => exact ⟨_,.own rfl (Object.own_put ..),.setter⟩

end JsProof.Test262.StrictCaller
