import ObjectProxyChain
import Test262ArrayConcatItems

/-!
Closed Script statements. Names are fresh, non-special globals. A trap
may read the target and the handle captured when its proxy is created.
No formals may shadow a captured name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProxy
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads)
open Proxies (Link)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

inductive Trap where
  | none
  | maximum
  | revokeOnSymbol
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Init where
  | plain
  | empty
  | proxy (revocable : Bool) (target : Option String) (trap : Trap)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Call where
  items : Elements
  first : Option Datum
  ref : String
  handle : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Action where
  | decl (name : String) (make : Init)
  | mark (name : String)
  | limit (name : String)
  | revoke (name : String)
  | check (call : Call) (length : Option Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Program := List Action

namespace Read

def name : Reader String := fun t => do
  let (n,t) ← word t
  guard (["a","b","c","d","h","obj","p","q","r","item","target","handle",
    "arrayProxy","arrayProxyProxy","spreadable","spreadableProxy",
    "spreadableLengthOutOfRange","proxyForArrayWithLengthOutOfRange"].any (fun x => decide (n=x)))
  return (n,t)

def limit : Parts := [.word "Number",.dot,.word "MAX_SAFE_INTEGER"]
def symbol : Parts := [.word "Symbol",.dot,.word "isConcatSpreadable"]
def revoke (x : String) : Parts := [.word x,.dot,.word "revoke",.lp,.rp,.semi]

def trap (x : String) (target : Option String) (revocable : Bool) : Reader Trap := fun t => do
  if let some t := take [.rc] t then return (.none,t)
  let (arg,t) ← word (← take [.word "get",.colon,.word "function",.lp] t)
  guard (arg = "_" ∨ arg = "_target")
  let ⟨.equal true false,_,_⟩::t ← take [.comma,.word "key",.rp,.lc,.word "if",.lp,.word "key"] t
    | Option.none
  if let some t := take [.str (ascii "length"),.rp,.lc] t then
    let t ← take (limit ++ [.semi,.rc,.rc]) (← returned t)
    let t := (take [.comma] t).getD t
    return (.maximum,← take [.rc] t)
  let some y := target | Option.none
  guard revocable
  let t ← take (symbol ++ [.rp,.lc] ++ revoke x ++ [.rc]) t
  return (.revokeOnSymbol,← take [.word y,.lb,.word "key",.rb,.semi,.rc,.rc] (← returned t))

def initializer (x : String) : Reader Init := fun t => do
  if let some t := take [.lc,.rc] t then return (.plain,t)
  if let some t := take [.lb,.rb] t then return (.empty,t)
  let wrapped := take [.word "Proxy",.dot,.word "revocable",.lp] t
  let t ← wrapped <|> take [.word "new",.word "Proxy",.lp] t
  let direct := (take [.lb,.rb] t).map fun t => (Option.none,t)
  let (target,t) ← direct <|> (name t).map fun (n,t) => (some n,t)
  let (method,t) ← trap x target wrapped.isSome (← take [.comma,.lc] t)
  return (.proxy wrapped.isSome target method,← take [.rp] t)

end Read
end JsProof.Test262.ArrayConcatProxy
