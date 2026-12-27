import Test262FrameRealm
import Test262GlobalNames

/-! A callback's formals and arguments are separate name sources. Only
ordinary functions with distinct simple parameters are accepted. A
restricted property vocabulary keeps @@species and coercion hooks intact. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FrameScripts
open Objects Values ArrayCallback

-- Captured locals and distinct simple formals share the same spelling
-- rules. A formal can shadow a captured local. Intrinsics, callbacks,
-- harness bindings and the one empty constructor remain inaccessible.
def variableName (s : String) : Bool :=
  !CallbackScripts.callbackName s && s != "foo" && JsProof.Test262.Realm.scriptIdentifier s

def readable (s : String) : Bool :=
  variableName s || CallbackScripts.callbackName s || s == "foo"

inductive Subject where
  | name (id : String)
  | receiver | arguments | evaluator
  | intrinsic (item : SearchScripts.Intrinsic)
  | arg (index : Nat)
  deriving Repr, Lean.ToExpr

inductive Property where
  | simple (item : SearchScripts.Property)
  | arg (index : Nat)
  deriving Repr, Lean.ToExpr

inductive Operand where
  | scalar (value : SearchScripts.Scalar)
  | subject (base : Subject)
  | read (base : Subject) (property : Property)
  | valueOf (base : Subject)
  | typeOf (base : Subject)
  | tag (base : Subject)
  deriving Repr, Lean.ToExpr

inductive Test where
  | leaf (value : Operand)
  | binary (op : CallbackScripts.Operator) (left right : Operand)
  | instanceOf (base : Operand) (prototype : ObjectId)
  deriving Repr, Lean.ToExpr

structure Part where
  negate : Bool
  test : Test
  deriving Repr, Lean.ToExpr

structure Formula where
  first : Part
  rest : List Part := []
  deriving Repr, Lean.ToExpr

inductive Allocation where
  | branded (kind : Brand)
  | routine (arity : Nat)
  | plain (value : SearchScripts.Term)
  | child
  deriving Repr, Lean.ToExpr

inductive ResultExpr where
  | value (expr : Formula)
  | fresh (kind : Allocation)
  | empty
  deriving Repr, Lean.ToExpr

inductive Body where
  | skip
  | assign (name : String) (expr : Formula)
  | increment (name : String)
  | finish (result : ResultExpr)
  | branch (test : Formula) (yes no : Body)
  | seq (first rest : Body)
  deriving Repr, Lean.ToExpr

structure Callback where
  params : List String
  code : Body
  deriving Repr, Lean.ToExpr

inductive Input where
  | plain (value : SearchScripts.Input)
  | fresh (kind : Allocation)
  | capture (items : List SearchScripts.Term)
  | prototype
  | evaluator
  | global
  | read (name : String) (property : SearchScripts.Property)
  | field (key : Key) (value : SearchScripts.Term)
  deriving Repr, Lean.ToExpr

inductive Target where
  | named (name : String)
  | literal (body : Callback)
  deriving Repr, Lean.ToExpr

structure Call where
  method : Method
  holder : Input
  explicit : Option Input
  callback : Target
  extra : List Input
  deriving Repr, Lean.ToExpr

inductive Expr where
  | input (value : Input)
  | call (c : Call)
  | instanceOf (value : Input) (prototype : ObjectId)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | declaration (name : String) (body : Callback)
  | constructor
  | bind (fresh : Bool) (name : String) (expr : Expr)
  | uninitialized (name : String)
  | write (receiver : Input) (key : SearchScripts.Property) (value : Expr)
  | skip (c : Call)
  | same (negative : Bool) (left right : Expr)
  | truth (expr : Expr)
  deriving Repr, Lean.ToExpr

end JsProof.Test262.FrameScripts
