import Test262Class

/-!
A closed source profile for computed properties. The primitive local can
change while property names and computed member references are evaluated.
A property definition keeps a method distinct from a field containing an
arrow, even if they always return the same primitive.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

inductive Prim where
  | undef | null | flag (value : Bool) | natural (n : Nat) | text (units : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Prim.datum : Prim → Datum
  | .undef => .undef
  | .null => .null
  | .flag b => .flag b
  | .natural n => .number (.ofNat n)
  | .text s => .text s

-- The nonnegative int32 interval is exactly representable as Number.
-- A bitwise OR of two members has no sign bit set.
def limit : Nat := 2147483647

inductive Form where
  | ordinary | arrow
  deriving Repr, DecidableEq, Lean.ToExpr

structure SourceFunction where
  kind : Form
  spelling : Text
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Global where
  | empty
  | cell (name : String)
  | localVar (name : String) (value : Prim)
  | emptyFunction (name : String)
  | generator (name : String) (finish : Prim)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Operand where
  | literal (value : Prim)
  | variable (name : String)
  | call (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Binary where
  | add | subtract | multiply | divide | bitOr
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Logic where
  | and | or | nullish
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expression where
  | functionKey (source : SourceFunction)
  | iteratorKey (name : String)
  | atom (x : Operand)
  | compute (op : Binary) (lhs rhs : Operand)
  | choose (condition yes no : Operand)
  | write (target : String) (rhs : Operand)
  | update (op : Binary) (target : String) (rhs : Operand)
  | select (op : Logic) (lhs rhs : Operand)
  | shortAssign (op : Logic) (target : String) (rhs : Operand)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Initializer where
  | constant (value : Prim)
  | arrow (result : Prim)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Method where
  | ordinary
  | getter
  | setter (parameter : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Definition where
  | field (value : Initializer)
  | function (kind : Method) (result : Prim)
  | capture (parameter : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Item where
  isStatic : Bool
  key : Expression
  definition : Definition
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Subject where
  | object (name : String)
  | classType (name : String) (receiver : Option String) (isDeclaration : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Access where
  | get | invoke | assign (value : Prim)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Receiver where
  | binding (name : String)
  | prototype (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Assignment where
  target : Receiver
  key : Expression
  viaString : Bool
  rhs : Prim
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Actual where
  | binding (name : String)
  | access (target : Receiver) (key : Expression) (viaString : Bool) (op : Access)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Assertion where
  actual : Actual
  expected : Prim
  message : Option Text := none
  before : Option Assignment := none
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  global : Global
  subject : Subject
  items : List Item
  statements : List Assertion
  deriving Repr, DecidableEq, Lean.ToExpr

end JsProof.Test262.Classes.WithComputed
