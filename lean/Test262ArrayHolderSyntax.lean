import ObjectArrayReceiver
import Test262ArrayDeleteCall
import Test262ArrayZeroRealm
import Test262OwnCheckRules

/-!
Keep the global holder, the property being read, the base of delete
and the string passed to hasOwnProperty as separate syntax.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHolder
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
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (sum)
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V

def lexAll := IteratorCells.lexAll

structure Home where
  name : String
  property : String
  construct : Bool
  items : IteratorCells.Elements
  deriving Lean.ToExpr, Repr

inductive Response where
  | predicate (op : ArrayDelete.Relation) (n : Nat) (yes no : Datum)
  | index (n : Nat) (yes no : Datum)
  | add
  deriving Lean.ToExpr, Repr

structure Handler where
  target : String
  property : String
  response : Response
  deriving Lean.ToExpr, Repr

inductive Goal where
  | truth
  | value (x : Datum)
  | length (n : Nat)
  | text (x : Text)
  deriving Lean.ToExpr, Repr

inductive Check where
  | own (k : Text) (b : Bool)
  | typeOf (field : String) (x : Text)
  deriving Lean.ToExpr, Repr

structure Program where
  home : Home
  body : Handler
  method : Method
  goal : Goal
  check : Check
  deriving Lean.ToExpr, Repr

namespace Read

def field : Reader String := fun t => do
  let (x,t) ← word (← take [.dot] t)
  guard (x == "arr" || x == "srcArr")
  return (x,t)

def owner : Reader String := fun t => do
  let (x,t) ← word t
  guard (x == "o" || x == "obj")
  return (x,t)

def create : Reader Bool := fun t => do
  if let some t := take [.lc,.rc] t then return (false,t)
  return (true,← take [.word "new",.word "Object",.lp,.rp] t)

def home : Reader Home := fun t => do
  let (name,t) ← owner (← take [.word "var"] t)
  let (ctor,t) ← create (← take [.eq] t)
  let (slot,t) ← field (← take [.semi,.word name] t)
  let (xs,t) ← IteratorCells.Read.array (← take [.eq] t)
  return (⟨name,slot,ctor,xs⟩,← take [.semi] t)

def predicate : Reader Response := fun t => do
  let (.choose op n yes no,t) ← ArrayDelete.Read.choose t | none
  return (.predicate op n yes no,t)

def index (idx : String) : Reader Response := fun t => do
  let t ← eq3 (← take [.word "if",.lp,.word "val"] t)
  let (n,t) ← small (← take [.word idx,.plus] t)
  let (yes,t) ← ArrayDelete.Read.response (← take [.rp] t)
  let (no,t) ← ArrayDelete.Read.response (← take [.word "else"] t)
  return (.index n yes no,t)

def response (fold : Bool) (idx : String) : Reader Response := fun t => do
  if fold then
    return (.add,← take [.word "prevVal",.plus,.word "curVal",.semi] (← returned t))
  predicate t <|> index idx t

def handler : Reader (Handler × Bool) := fun t => do
  let fold := (take (header true) t).isSome
  let idx := if (take (header fold) t).isSome then "idx" else "Idx"
  let t ← ArrayDelete.Read.cbHeader fold t
  let (name,t) ← owner (← take [.word "delete"] t)
  let (prop,t) ← field t
  let (resp,t) ← response fold idx (← take [.semi] t)
  return ((⟨name,prop,resp⟩,fold),← take [.rc] t)

end Read
end JsProof.Test262.ArrayHolder
