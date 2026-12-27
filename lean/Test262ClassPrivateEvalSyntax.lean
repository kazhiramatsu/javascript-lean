import Test262ClassFresh

/-!
Direct eval shares its caller's private environment. A parsed inner
Script keeps the exact UTF-16 argument. The operations available at an
initializer, a method and a probe for an unbound private name are
distinct. No failure of the subset parser stands for a syntax error.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

abbrev Tokens := Classes.Tokens
abbrev lexAll := Classes.lexAll

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v :=
  Fresh.splitBind ok

inductive Base where
  | receiver
  | construct (name : String)
  | local (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Code where
  text : Text
  marker : Option String
  target : Base
  label : String
  op : Fresh.Operation
  deriving Repr, DecidableEq, Lean.ToExpr

def Code.access (c : Code) (returns : Bool) : Fresh.Access :=
  ⟨.receiver,c.label,c.op,returns⟩

inductive Location where
  | constructor
  | method (name : String) (later : Option (String × String))
  | field (key : String)
  | outside
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Host where
  | classBody (name : String) (binding : Option String) (site : Location)
  | variable (name : String)
  | function (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Early where
  marker : String
  host : Host
  code : Code
  expect : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

structure Initializer where
  slot : Fresh.Item
  code : Code
  thenRead : Option String
  field : String
  expect : Datum
  deriving Repr, DecidableEq, Lean.ToExpr

structure Method where
  slot : Fresh.Item
  code : Code
  name : String
  params : List String
  returns : Bool
  other : Fresh.Item
  args : List Datum
  thenRead : Option String
  expect : Datum
  called : String
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.item (m : Method) : Fresh.Item :=
  ⟨m.name,m.slot.isStatic,false,.method,m.params.length,.access (m.code.access m.returns)⟩

inductive Program where
  | early (test : Early)
  | field (test : Initializer)
  | method (test : Method)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Cause where
  | syntax
  | brand
  | undefinedCall
  deriving Repr, DecidableEq

inductive Event where
  | caught (why : Cause)
  | same (actual expected : Datum)
  deriving Repr, DecidableEq
end JsProof.Test262.Classes.PrivateEval
