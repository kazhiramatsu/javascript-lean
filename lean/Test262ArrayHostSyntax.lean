import ObjectArraySearchSparse
import ObjectArguments
import ObjectDate
import Test262ArrayFormalsRealm
import Test262ArrayDeleteSetup

/-!
Generic searches on constructed and callable objects, boxed Numbers,
a prototype shadow, and the indexed projection of arguments objects.
Member reads used as search operands are kept distinct from literals.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHost
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (eq3 returned)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (numberProto objectCtor errorProto)
open ArrayDelete.Read (location)
open Defaults (Formal arity)
open ArraySearch (Method Ops Trail Request)
open ArraySearch.Gap (Replayed Plain)

def lexAll := IteratorCells.lexAll
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Entry := Nat × Datum

inductive Construct where
  | epoch (n : Nat)
  | regexp (s : Text)
  | syntaxError
  deriving Repr, Lean.ToExpr

inductive Host where
  | branded (ctor : Construct) (lengthFirst : Bool) (size : Nat) (entry : Entry)
  | arguments (expression : Bool) (items : List Datum)
  | callable (formals : List Formal) (entries : List Entry)
  | number (argument size position : Nat)
  | mapped (value : Datum) (position : Nat)
  | nested (left right : Datum)
  | shadow (position : Nat)
  deriving Repr, Lean.ToExpr

inductive Needle where
  | literal (d : Datum)
  | member (index : Nat)
  | identity (id : ObjectId)
  deriving Repr, Lean.ToExpr

structure Query where
  method : Method
  needle : Needle
  want : Datum
  strict : Bool := false
  deriving Repr, Lean.ToExpr

structure Program where
  host : Host
  queries : List Query
  deriving Repr, Lean.ToExpr

def methodName : Method → String
  | .indexOf => "indexOf"
  | .lastIndexOf => "lastIndexOf"
  | .includes => "includes"

namespace Read

def method : Reader Method := fun t => do
  let (x,t) ← word t
  match x with
  | "indexOf" => return (.indexOf,t)
  | "lastIndexOf" => return (.lastIndexOf,t)
  | _ => none

def call : Reader Method := fun t => do
  let (m,t) ← method (← take [.word "Array",.dot,.word "prototype",.dot] t)
  return (m,← take [.dot,.word "call",.lp] t)

def needle (name : String) : Reader Needle := fun t => do
  if let some (k,t) := location name t then return (.member k,t)
  let (x,t) ← value t
  return (.literal x,t)

def endQuery (m : Method) (n : Needle) : Reader Query := fun t => do
  let (d,t) ← value (← take [.rp,.comma] t)
  return (⟨m,n,d,false⟩,← endAssertion t)

def query (name : String) : Reader Query := fun t => do
  let (m,t) ← call (← take same t)
  let (a,t) ← needle name (← take [.word name,.comma] t)
  endQuery m a t

def queries (name : String) : Nat → Tokens → Option (List Query)
  | 0,_ => none
  | n+1,t => do
    let (q,t) ← query name t
    if t.isEmpty then return [q]
    return q :: (← queries name n t)

def length : Reader Nat := fun t => do
  let (n,t) ← small (← take [.word "obj",.dot,.word "length",.eq] t)
  guard (decide (n ≤ Arrays.maxLength))
  return (n,← take [.semi] t)

def field : Reader Entry := fun t => do
  let (k,t) ← location "obj" t
  let (d,t) ← value (← take [.eq] t)
  return ((k,d),← take [.semi] t)

def constructor : Reader Construct := fun t => do
  let (name,t) ← word (← take (binding "obj" ++ [.word "new"]) t)
  let t ← take [.lp] t
  match name with
  | "Date" =>
    let (n,t) ← small t
    guard (decide (n ≤ 8640000000000000))
    return (.epoch n,← take [.rp,.semi] t)
  | "RegExp" =>
    if let some t := take [.rp,.semi] t then return (.regexp [],t)
    let (s,t) ← text t
    guard (s.all fun c => 97 ≤ c && c ≤ 122)
    return (.regexp s,← take [.rp,.semi] t)
  | "SyntaxError" => return (.syntaxError,← take [.rp,.semi] t)
  | _ => none

def branded (t : Tokens) : Option Program := do
  let (b,t) ← constructor t
  if let some (n,t) := length t then
    let (x,t) ← field t
    return ⟨.branded b true n x,← queries "obj" 12 t⟩
  let (x,t) ← field t
  let (n,t) ← length t
  return ⟨.branded b false n x,← queries "obj" 12 t⟩

def callable (t : Tokens) : Option Program := do
  let (params,t) ← ArrayFormals.Read.fn t
  let (entries,t) ← ArrayFormals.Read.fields 20 t
  return ⟨.callable params entries,← queries "obj" 12 t⟩

end Read
end JsProof.Test262.ArrayHost
