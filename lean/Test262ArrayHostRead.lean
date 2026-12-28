import Test262ArrayHostSyntax

/-!
A successful conjunction requires the second search to execute.
The one write through an arguments object must target an unmapped
index so the strict and ordinary Script projections agree.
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

namespace Read

def actuals : Nat → Reader (List Datum)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rp] t then return ([],t)
    let (v,t) ← value t
    if let some t := take [.rp] t then return ([v],t)
    let (xs,t) ← actuals n (← take [.comma] t)
    return (v::xs,t)

def arguments (t : Tokens) : Option Program := do
  let wrap := take (binding "obj" ++ [.lp]) t
  let t ← returned (← take [.word "function",.word "fun",.lp,.rp,.lc] (wrap.getD t))
  let t ← take [.word "arguments",.semi,.rc] t
  let start := if wrap.isSome then [.lp] else binding "obj" ++ [.word "fun",.lp]
  let (xs,t) ← actuals 16 (← take start t)
  let tail : Parts := if wrap.isSome then [.rp,.semi] else [.semi]
  return ⟨.arguments wrap.isSome xs,← queries "obj" 12 (← take tail t)⟩

def declaration : Parts :=
  binding "func" ++ [.word "function",.lp,.word "a",.comma,.word "b",.rp,.lc]

def nested (t : Tokens) : Option Program := do
  let (x,t) ← query "arguments" (← take declaration t)
  let (y,t) ← query "arguments" t
  let (z,t) ← query "arguments" t
  let (a,t) ← value (← take [.rc,.semi,.lp,.word "function",.lp,.rp,.lc,.word "func",.lp] t)
  let (b,t) ← value (← take [.comma,.word "arguments",.comma] t)
  let [] ← take [.comma,.word "Object",.dot,.word "prototype",.rp,.semi,.rc,.rp,.lp,.rp,.semi] t
    | none
  return ⟨.nested a b,[x,y,z]⟩

def emptyFn : Parts := [.word "function",.lp,.rp,.lc,.rc,.semi]

def mapped (t : Tokens) : Option Program := do
  let (k,t) ← location "arguments" (← take (binding "targetObj" ++ emptyFn ++ declaration) t)
  guard (decide (2 ≤ k))
  let (m,t) ← call (← returned (← take ([.eq] ++ emptyFn) t))
  let (x,t) ← value (← eq3 (← take [.word "arguments",.comma,.word "targetObj",.rp] t))
  let ⟨.logical .andOp,_,_⟩::t := t | none
  let (n,t) ← call t
  let (slot,t) ← location "arguments" (← take [.word "arguments",.comma] t)
  let (y,t) ← value (← eq3 (← take [.rp] t))
  let (a,t) ← value (← take [.semi,.rc,.semi,.word "assert",.lp,.word "func",.lp] t)
  let [] ← endAssertion (← take [.comma,.word "targetObj",.rp] t) | none
  return ⟨.mapped a k,[⟨m,.identity control,x,true⟩,⟨n,.member slot,y,true⟩]⟩

def number (t : Tokens) : Option Program := do
  let prefixKeys : Parts := [.word "Number",.dot,.word "prototype"]
  let (k,t) ← ArrayDelete.Read.keyIndex (← take prefixKeys t)
  let (size,t) ← small (← take ([.eq,.word "isNaN",.semi] ++ prefixKeys ++
    [.dot,.word "length",.eq]) t)
  let (m,t) ← call (← take ([.semi] ++ same) t)
  let (n,t) ← small t
  let (q,[]) ← endQuery m (.identity control) (← take [.comma,.word "isNaN"] t) | none
  return ⟨.number n size k,[q]⟩

def shadow (t : Tokens) : Option Program := do
  let (k,t) ← ArrayDelete.Read.keyIndex (← take [.word "Array",.dot,.word "prototype"] t)
  let rootRef : Parts := [.word "Object",.dot,.word "prototype"]
  let (m,t) ← method (← take ([.eq,.word "Object",.semi] ++ same ++ [.lb] ++ rootRef ++
    [.rb,.dot]) t)
  let (q,[]) ← endQuery m (.identity root) (← take ([.lp] ++ rootRef) t) | none
  return ⟨.shadow k,[q]⟩

end Read

def parse (t : Tokens) :=
  Read.branded t <|> Read.callable t <|> Read.arguments t <|> Read.nested t <|>
    Read.mapped t <|> Read.number t <|> Read.shadow t
end JsProof.Test262.ArrayHost
