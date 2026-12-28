import Test262ArrayPrepareObserve
import Test262IteratorResizeCallbackSyntax

/-!
Small callback bodies with observable global writes, conditional
forward and backward index updates and no implicit reads of this.
Preserve formal names so a parameter can shadow a global binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorResizeCallback.lexAll
abbrev Variables := List (String × Datum)

inductive Arg where
  | data (d : Datum)
  | name (s : String)
  deriving Lean.ToExpr, Repr

inductive Expr where
  | leaf (a : Arg)
  | binary (op : CallbackScripts.Operator) (a b : Arg)
  | either (left right : Expr)
  deriving Lean.ToExpr, Repr

inductive Action where
  | save (name : String) (e : Expr)
  | count (name : String)
  | write (sub : Bool) (n : Nat) (e : Expr)
  deriving Lean.ToExpr, Repr

structure Command where
  test : Option Expr
  effect : Action
  deriving Lean.ToExpr, Repr

structure Function where
  params : List String
  body : List Command
  answer : Option Expr
  deriving Lean.ToExpr, Repr

inductive Extra where
  | text | boolean
  deriving Lean.ToExpr, Repr, DecidableEq

def Extra.prop : Extra → Key
  | .text => key "i"
  | .boolean => key "true"

inductive Input where
  | listed (name : String) (xs : IteratorCells.Elements) (properties : List (Extra × Datum))
  | ordinary (fields : IteratorCells.PropertiesList) (extra : Option Datum) (size : Nat)
  deriving Lean.ToExpr, Repr

def Input.name : Input → String
  | .listed name .. => name
  | .ordinary .. => "obj"

def Input.ordinaryCall : Input → Bool
  | .listed .. => false
  | .ordinary .. => true

inductive Capture where
  | bind (name : String)
  | same (v : Datum)
  | truth | ignore
  deriving Lean.ToExpr, Repr

inductive Claim where
  | variableIs (name : String) (v : Option Datum)
  | property (k : Key) (v : Datum)
  deriving Lean.ToExpr, Repr

structure Program where
  vars : Variables
  fn : Function
  input : Input
  method : Method
  initial : Option Datum
  capture : Capture
  checks : List Claim
  deriving Lean.ToExpr, Repr

namespace Read

def variableName (x : String) : Bool :=
  ["called","callCnt","accessed","result","result1","result2","testResult"].contains x

def argument : Reader Arg := fun t => do
  if let some (d,r) := value t then return (.data d,r)
  let (x,t) ← word t
  guard (variableName x || ["prevVal","curVal","val","idx","obj","o"].contains x)
  return (.name x,t)

def operator : Reader CallbackScripts.Operator
  | ⟨.word ">",_,_⟩::t => some (.gt,t)
  | ⟨.word "<",_,_⟩::t => some (.lt,t)
  | ⟨.word "!==",_,_⟩::t => some (.strict true,t)
  | ⟨.equal true false,_,_⟩::t => some (.strict false,t)
  | _ => none

def test : Reader Expr := fun t => do
  let (a,t) ← argument t
  if let some (op,u) := operator t then
    let (b,r) ← argument u
    return (.binary op a b,r)
  return (.leaf a,t)

def either : Reader Expr := fun t => do
  let (x,t) ← test t
  if let ⟨.word "||",_,_⟩::u := t then
    let (y,r) ← test u
    return (.either x y,r)
  return (x,t)

def expr : Reader Expr := fun t => do
  if let some u := take [.lp] t then
    let (x,v) ← either u
    return (x,← take [.rp] v)
  either t

end Read
end JsProof.Test262.ArrayEffects
