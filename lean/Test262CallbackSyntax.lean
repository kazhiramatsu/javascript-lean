import Test262CallbackLex

/-! Closed callback formals, ordered effects, short-circuit boolean
tests and whole-file observations. Callback declarations occupy a separate
set of names. Formal parameters can shadow ordinary top-level names. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CallbackScripts
open Objects Values

abbrev Term := SearchScripts.Term
abbrev Property := SearchScripts.Property
abbrev Input := SearchEffects.Input
abbrev Fault := SearchEffects.Fault

def variableName (s : String) : Bool :=
  SearchEffects.localName s ||
  ["testResult","newArr","called","srcArr","kValue","callCnt","resArr","initialValue","res",
    "callCount","testResult1","testResult2","thisArg","objString","arg","bCalled","results",
    "fun","lengthAccessed","loopAccessed","objArray","objBoolean","objNumber","lastIdx","kIndex",
    "objFunction","firstStepOccured","secondStepOccured","accessed2","o1","o2","tempVal",
    "initVal","bPar","parCnt","cbCount","callbackfnAccessed","calledForThree","firstResult",
    "secondResult","firstIndex","secondIndex","resultOne","resultTwo","calledWithIndex"].contains s

def callbackName (s : String) : Bool :=
  ["callbackfn","callbackfn1","callbackfn2","cb","predicate","callback"].contains s

def formalName (s : String) : Bool :=
  ["val","idx","obj","Idx","o","prevVal","curVal","preVal","accum","x","y","v","i","a",
    "b","value","index","array","element","acc","current","previous","e"].contains s

def readableName (s : String) := variableName s || callbackName s || formalName s

inductive Operand where
  | scalar (s : SearchScripts.Scalar)
  | name (id : String)
  | receiver
  | read (name : String) (key : Property)
  | typeOf (name : String)
  | argCount
  | tag (name : String)
  deriving Repr, Lean.ToExpr

inductive Operator where
  | gt | lt | strict (negate : Bool) | numericEq (negate : Bool) | add
  deriving Repr, Lean.ToExpr

inductive Instance where
  | number | string | boolean | array | object | function
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Test where
  | leaf (arg : Operand)
  | binary (op : Operator) (left right : Operand)
  | instanceOf (arg : Operand) (kind : Instance)
  deriving Repr, Lean.ToExpr

structure Part where
  negated : Bool
  test : Test
  deriving Repr, Lean.ToExpr

structure Formula where
  left : Part
  rest : Option (Bool × Part) := none
  deriving Repr, Lean.ToExpr

inductive Action where
  | assign (id : String) (value : Formula)
  | increment (id : String)
  | write (id : String) (key : Property) (value : Formula)
  | remove (id : String) (key : Property)
  deriving Repr, Lean.ToExpr

inductive Return where
  | value (expr : Formula)
  | fail (kind : Fault)
  | empty
  deriving Repr, Lean.ToExpr

inductive Body where
  | actions (items : List Action)
  | finish (result : Return)
  | branch (test : Formula) (yes no : Body)
  | seq (first rest : Body)
  deriving Repr, Lean.ToExpr

structure Callback where
  params : List String
  body : Body
  deriving Repr, Lean.ToExpr

structure Call where
  method : ArrayCallback.Method
  holder : Input
  explicit : Option Input
  args : List Input
  deriving Repr, Lean.ToExpr

inductive Expr where
  | input (item : Input)
  | call (c : Call)
  | hasOwn (base : Term) (k : Property)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | declaration (name : String) (code : Callback)
  | bind (fresh : Bool) (id : String) (expr : Expr)
  | uninitialized (id : String)
  | write (base : Term) (property : Property) (expr : Expr)
  | define (property : SearchEffects.Definition)
  | setPrototype (prototype : String)
  | setMethod (base : Term) (name : SearchEffects.HookName) (method : SearchEffects.Program)
  | skip (c : Call)
  | same (negate : Bool) (left right : Expr)
  | truth (expr : Expr)
  | throws (failure : Fault) (c : Call)
  deriving Repr, Lean.ToExpr

end JsProof.Test262.CallbackScripts
