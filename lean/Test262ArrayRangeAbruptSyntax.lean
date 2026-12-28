import Test262ArrayBorrow
import ObjectIntegrityOrdinary
import ObjectProxyDeleteLaws

/-!
A throwing has or deleteProperty trap, a throwing setter and a
non-configurable own property are independent failure sources.
Keep the source's error assertion separate from each operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRangeAbrupt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open Properties (Fields)
open ArrayThis.Read (eq3)
open ArrayEdge.Read (throwing)
open Proxies

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
def lexAll := IteratorCells.lexAll

inductive Trap where
  | has
  | remove (name : Text)
  deriving Repr, Lean.ToExpr

inductive Descriptor where
  | fixed | setter
  deriving Repr, Lean.ToExpr

inductive Effect where
  | trap (kind : Trap)
  | define (field : Text) (desc : Descriptor)
  deriving Repr, Lean.ToExpr

structure Receiver where
  field : Option (Text × Datum)
  size : Nat
  effect : Effect
  deriving Repr, Lean.ToExpr

inductive Error where
  | builtin | user
  deriving Repr, Lean.ToExpr

structure Move where
  receiver : Receiver
  target : Nat
  fromIndex : Nat
  error : Error
  deriving Repr, Lean.ToExpr

inductive Program where
  | moving (m : Move)
  | filling (first : Datum) (o : Receiver) (error : Error)
  | reverse (datum : Datum)
  | prepend (datum : Datum)
  deriving Repr, Lean.ToExpr

namespace Read

def field : Reader Text := fun t => do
  let (s,t) ← text t
  let n ← (Key.string s).arrayIndex
  guard (indexKey n = .string s)
  return (s,t)

def literalField : Reader (Text × Datum) := fun t => do
  let (k,t) ← field t
  let (v,t) ← value (← take [.colon] t)
  return ((k,v),← take [.comma] t)

def details (x : String) : Reader (Option (Text × Datum) × Nat) := fun t => do
  let t ← take (binding x ++ [.lc]) t
  let (f,t) := match literalField t with
    | some (f,t) => (some f,t)
    | none => (none,t)
  let (n,t) ← small (← take [.word "length",.colon] t)
  return ((f,n),← take [.rc,.semi] t)

def fail : Tokens → Option Tokens := fun t => do
  take [.word "new",.word "Test262Error",.lp,.rp,.semi] (← throwing t)

def proxy : Reader Effect := fun t => do
  let (which,t) ← word (← take (binding "p" ++ [.word "new",.word "Proxy",.lp,
    .word "o",.comma,.lc]) t)
  let t ← take [.colon,.word "function",.lp] t
  let tail : Parts := [.rc,.rc,.rp,.semi]
  if which = "has" then
    let t ← fail (← take [.rp,.lc] t)
    return (.trap .has,← take tail t)
  guard (which = "deleteProperty")
  let (k,t) ← text (← eq3 (← take [.word "t",.comma,.word "prop",.rp,
    .lc,.word "if",.lp,.word "prop"] t))
  let t ← fail (← take [.rp,.lc] t)
  return (.trap (.remove k),← take (.rc::tail) t)

def descriptor (x : String) : Reader Effect := fun t => do
  let (k,t) ← field (← take [.word "Object",.dot,.word "defineProperty",.lp,.word x,.comma] t)
  let t ← take [.comma,.lc] t
  if let some t := take [.word "configurable",.colon,.word "false",.comma,
      .word "writable",.colon,.word "true",.rc,.rp] t then
    return (.define k .fixed,← endLine t)
  let t ← fail (← take [.word "set",.colon,.word "function",.lp,.rp,.lc] t)
  return (.define k .setter,← endLine (← take [.rc,.rc,.rp] t))

def error : Reader Error := fun t => do
  if let some t := take (raises "TypeError") t then return (.builtin,t)
  return (.user,← take (raises "Test262Error") t)

def method (x : String) : Parts :=
  [.word "Array",.dot,.word "prototype",.dot,.word x,.dot,.word "call",.lp]

end Read
end JsProof.Test262.ArrayRangeAbrupt
