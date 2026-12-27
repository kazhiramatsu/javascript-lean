import Test262AsyncGeneratorForm
import Test262AsyncEdgeComplete

/-!
A two-branch delegate with a lexical counter. Getter labels, all observed names and values, method arguments, callback assertions and return values are part of the parsed program. Identities are scoped to a fresh Script execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open Values (Text Datum)

abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev Val := Objects.Value

inductive Method where
  | next | leave | raise
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .next => "next"
  | .leave => "return"
  | .raise => "throw"

structure Pair where
  getter : Text
  call : Text
  deriving Repr, Lean.ToExpr

structure Wrapper where
  name : Text
  sites : Pair
  deriving Repr, Lean.ToExpr

structure ResultObject where
  wrapper : Option Wrapper
  name : Text
  getValue : Text
  value : Text
  getDone : Text
  done : Bool
  deriving Repr, Lean.ToExpr

inductive Origin where
  | getters (active : Pair) (other : Text)
  | method (firstGet firstValue : Text)
  deriving Repr, Lean.ToExpr

structure Setup where
  asyncMode : Bool
  method : Method
  first : Origin
  iterator : Text
  labels : Pair
  answer1 : ResultObject
  answer2 : ResultObject
  deriving Repr, Lean.ToExpr

structure Body where
  before : Text
  tail : Option (Text × Text)
  deriving Repr, Lean.ToExpr

structure Request where
  method : Method
  arg : Option Text
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.input (r : Request) : Datum :=
  match r.arg with | some txt => .text txt | none => .undef

structure Reply where
  value : Text
  done : Bool
  deriving Repr, DecidableEq

inductive Member where
  | name | receiver | receiverName | length | value
  | argument (i : Nat) (typeOf : Bool)
  deriving Repr, Lean.ToExpr

inductive Query where
  | observed (index : Nat) (field : Member)
  | length | value | done
  deriving Repr, Lean.ToExpr

structure Claim where
  query : Query
  expected : Val
  deriving Repr, Lean.ToExpr

structure Round where
  request : Request
  tests : List Claim
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  form : AsyncDelegate.Form
  body : Body
  initialSize : Nat
  rounds : List Round
  calls : Nat
  deriving Lean.ToExpr

structure Event where
  name : Text
  receiver : Option Nat := none
  arguments : Option (List Val) := none
  value : Option Text := none
  deriving Repr, DecidableEq

def Event.get (label : Text) (id : Nat) : Event := {name := label,receiver := some id}
def Event.call (label : Text) (id : Nat) (args : List Val) : Event :=
  {name := label,receiver := some id,arguments := some args}
def Event.result (label v : Text) : Event := {name := label,value := some v}

def ascii (str : String) : Text := (bytes str).map Char.toNat

end JsProof.Test262.AsyncYieldStar
