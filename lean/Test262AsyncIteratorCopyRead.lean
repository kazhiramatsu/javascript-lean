import Test262AsyncIteratorCopySyntax

/-!
The source has a single asyncTest(async function () { ... }) call.
Its parameter scope is empty and intrinsic names cannot be rebound.
Collect the precise mutation list before awaiting the public promise.
An optional failure message must be an inert string literal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)

namespace Read

def enter (ts : Tokens) : Option Tokens := do
  let ⟨.word "function",_,false⟩::t ← take [.word "asyncTest",.lp,.word "async"] ts | none
  take [.lp,.rp,.lc] t

theorem adjacent (pos : Nat) (t : Tokens) :
    enter (⟨.word "asyncTest",0,false⟩::⟨.lp,9,false⟩::⟨.word "async",10,false⟩::
      ⟨.word "function",pos,true⟩::t) = none := rfl

def plain (t : Tokens) (x : String) : Option (Input × Tokens) := do
  let t ← take (rhs x ++ [.word "Object",.dot,.word "create",.lp,.word "null",.rp,.semi]) t
  let (len,t) ← match take [.word x,.dot,.word "length",.eq] t with
    | none => some (none,t)
    | some t => do
      let (n,t) ← number t
      guard (n ≤ 8)
      pure (some n,← take [.semi] t)
  let (xs,t) ← entries [.word x] 10 t
  return (.plain len xs true,← take [.word x,.rp,.semi] (← awaitCall "array" t))

def proto (which : Box) : String × Parts :=
  match which with
  | .big => ("BigInt",[.bigint 1])
  | .number => ("Number",[.decimal 1])
  | .boolean => ("Boolean",[.word "true"])
  | .symbol => ("Symbol",[.word "Symbol",.lp,.rp])

def boxed : Reader Input := fun t => do
  let (k,_) ← word t
  let which ← match k with
    | "BigInt" => some Box.big
    | "Number" => some Box.number
    | "Boolean" => some Box.boolean
    | "Symbol" => some Box.symbol
    | _ => none
  let (constructor,argument) := proto which
  let head : Parts := [.word constructor,.dot,.word "prototype"]
  let (n,t) ← number (← take (head ++ [.dot,.word "length",.eq]) t)
  guard (n ≤ 8)
  let (xs,t) ← entries head 10 (← take [.semi] t)
  return (.boxed which n xs,← take (argument ++ [.rp,.semi]) (← awaitCall "result" t))

def simple : Reader (Input × String) := fun t => do
  if let some t := awaitCall "result" t then
    let (s,t) ← text t
    return ((.text s,"result"),← take [.rp,.semi] t)
  if let some t := take (rhs "fn" ++ [.word "function",.lp,.word "a",.comma,.word "b",.rp,
      .lc,.rc,.semi]) t then
    let (xs,t) ← entries [.word "fn"] 10 t
    return ((.function xs,"result"),← take [.word "fn",.rp,.semi] (← awaitCall "result" t))
  if let some t := take (rhs "items" ++ [.word "new",.word "ArrayBuffer",.lp]) t then
    let (n,t) ← number t
    let t ← awaitCall "result" (← take [.rp,.semi] t)
    return ((.buffer n,"result"),← take [.word "items",.rp,.semi] t)
  if let some (src,t) := plain t "arrayLike" then return ((src,"array"),t)
  if let some (src,t) := plain t "notArrayLike" then return ((src,"array"),t)
  let (src,t) ← boxed t
  return ((src,"result"),t)

def caller : Reader (Input × List Edit × String) := fun t => do
  if let some t := take (rhs "items" ++ [.lb]) t then
    let (xs,t) ← list cell 9 t
    let t ← take ([.semi] ++ rhs "promise" ++ factory ++ [.word "items",.rp,.semi]) t
    let (changes,t) ← edits 7 t
    let t ← take (rhs "result" ++ [.word "await",.word "promise",.semi]) t
    return ((.array xs false,changes,"result"),t)
  let ((input,result),t) ← simple t
  return ((input,[],result),t)

def explicitInput : Reader Input := fun t => do
  if let some t := take [.lb] t then
    let (xs,t) ← list cell 9 t
    return (.array xs true,← take [.dot,.word "values",.lp,.rp] t)
  object t

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← Read.enter ts
  if let some t := take (Read.rhs "expected" ++ [.lb]) t then
    let (expected,t) ← Read.list datum 10 t
    let (input,t) ← Read.explicitInput (← take ([.semi] ++ Read.rhs "input") t)
    let t ← Read.awaitCall "output" (← take [.semi] t)
    let t ← Read.compare "output" (← take [.word "input",.rp,.semi] t)
    Read.finish (← take [.word "expected"] t)
    return ⟨true,input,[],expected⟩
  let ((input,edits,result),t) ← Read.caller t
  let (expected,t) ← Read.list datum 10 (← take [.lb] (← Read.compare result t))
  Read.finish t
  return ⟨false,input,edits,expected⟩
end JsProof.Test262.AsyncIteratorCopy
