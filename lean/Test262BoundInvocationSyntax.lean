import ObjectBoundConstruct
import Test262ArgumentsState
import ObjectTag
import Test262RuntimeLex

/-! Typed syntax for a closed function expression, bind and one
subsequent call or construction. Values in the argument lists are
primitive literals. Every object in the input is freshly allocated. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundInvocation
open Objects
open Values (Text Datum)

structure Field where
  key : Text
  value : Datum
  deriving Repr, Lean.ToExpr

structure Local where
  name : String
  fields : List Field
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | absent
  | literal (fields : List Field)
  | named (id : String)
  deriving Repr, Lean.ToExpr

inductive Atom where
  | constant (d : Datum)
  | binding (x : String)
  | receiver
  | property (key : Text)
  | tag
  | argument (index : Nat)
  | count
  | typeOf (name : String)
  deriving Repr, Lean.ToExpr

inductive Term where
  | leaf (x : Atom)
  | append (a b : Term)
  | equal (a b : Term)
  | both (a b : Term)
  deriving Repr, Lean.ToExpr

inductive Body where
  | plain (t : Term)
  | boxed (t : Term)
  | record (name : String) (writes : List (Text × Term))
  deriving Repr, Lean.ToExpr

structure Function where
  name : String
  params : List String
  body : Body
  deriving Repr, Lean.ToExpr

inductive Readout where
  | self
  | owns (key : Text)
  | field (key : Text)
  | unbox
  deriving Repr, Lean.ToExpr

structure Observation where
  read : Readout
  expected : Atom
  deriving Repr, Lean.ToExpr

structure Program where
  outer : Option Local
  inherited : Option Field
  fn : Function
  wrapper : String
  receiver : Receiver
  bound : List Datum
  actual : List Datum
  instanceName : Option String
  observations : List Observation
  deriving Repr, Lean.ToExpr

def bindingValue (d : Datum) : Objects.Value := .primitive d

def key (name : String) := Key.string (Assignments.ascii name)

def ordinary (name : Text) := DescriptorScripts.ordinaryName name &&
  name != Assignments.ascii "caller" && name != Assignments.ascii "arguments" &&
  name != Assignments.ascii "prototype"

def initial : DescriptorScripts.Store := ⟨[{},DescriptorScripts.normalObject],{}⟩

def global : ObjectId := 1

def scriptThis (strict : Bool) : Objects.Value → Objects.Value
  | .primitive .undef => if strict then .undef else .object global
  | v => v

theorem object_receiver (strict : Bool) (i : ObjectId) :
    scriptThis strict (.object i) = .object i := rfl

theorem default_receivers :
    scriptThis false .undef = .object global ∧ scriptThis true .undef = .undef := ⟨rfl,rfl⟩

end JsProof.Test262.BoundInvocation
