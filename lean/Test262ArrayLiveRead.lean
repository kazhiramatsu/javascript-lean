import Test262ArrayLiveSyntax

/-!
Distinguish a write to the prototype's length from the subsequent
receiver read. The mark array is identified by the same spelling at
each read and write, with short-circuit and postfix restrictions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLive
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
open ArrayDelete.Read (location cbHeader)
open ArrayOrder (Monitor)

namespace Read

def assertResult (ts : Tokens) : Option Datum := do
  let (x,t) ← value (← take [.rp,.comma] ts)
  let [] ← endAssertion t | none
  return x

def size (t : Tokens) : Option Program := do
  let proto : Parts := ArrayDelete.Read.parent ++ [.dot,.word "length"]
  let t ← take ([.word "var",.word "storeProtoLength",.semi] ++ header true) t
  let t ← eq3 (← take [.lp,.word "obj",.dot,.word "length"] (← returned t))
  let (tested,t) ← small t
  let t ← take ([.rp,.semi,.rc,.word "storeProtoLength",.eq] ++ proto ++ [.semi] ++ proto ++ [.eq]) t
  let (written,t) ← small t
  guard (decide (written ≤ Arrays.maxLength))
  let (xs,t) ← IteratorCells.Read.array (← take ([.semi] ++ same) t)
  let (seed,t) ← value (← take [.dot,.word "reduce",.lp,.word "callbackfn",.comma] t)
  return ⟨xs,.reduce,.size written tested,some seed,.result (← assertResult t)⟩

def sum (t : Tokens) : Option Program := do
  let (seed,t) ← value (← take (binding "initialValue") t)
  let t ← take [.semi,.word "function",.word "callbackfn",.lp,.word "accum",.comma,
    .word "val",.comma,.word "idx",.comma,.word "obj",.rp,.lc,.word "accum",.word "+=",
    .word "val",.semi] t
  let (xs,t) ← IteratorCells.Read.array (← take ([.word "accum",.semi,.rc] ++ same) (← returned t))
  let t ← take [.dot,.word "reduceRight",.lp,.word "callbackfn",.comma,.word "initialValue"] t
  return ⟨xs,.reduceRight,.sum,some seed,.result (← assertResult t)⟩

def monitor : Reader Monitor := fun t => do
  let t ← post "++" (← take (header false ++ [.word "called"]) t)
  let t ← eq3 (← take [.word "if",.lp,.word "toIndex",.lb,.word "idx",.rb] t)
  let ⟨.logical .andOp,_,_⟩::t ← take [.word "undefined",.rp,.lc,.word "if",.lp,
    .word "idx",.word "!==",.decimal 0] t | none
  let t ← eq3 (← take [.word "toIndex",.lb,.word "idx",.minus,.decimal 1,.rb] t)
  let (a,t) ← returning (← take [.word "undefined",.rp,.lc] t)
  let (n,t) ← small (← take [.rc,.word "toIndex",.lb,.word "idx",.rb,.eq] t)
  let (b,t) ← returning (← take [.semi] t)
  let (c,t) ← returning (← take [.rc,.word "else",.lc] t)
  return (⟨false,n,.stop a b c⟩,← take [.rc,.rc] t)

def order (t : Tokens) : Option Program := do
  let (n,t) ← small (← take (binding "toIndex" ++ [.lb,.rb,.semi] ++ binding "called") t)
  let (m,t) ← monitor (← take [.semi] t)
  let (xs,t) ← IteratorCells.Read.array (← take (binding "newArr") t)
  let t ← take [.dot,.word "filter",.lp,.word "callbackfn",.comma,.word "undefined",.rp,.semi] t
  let (len,t) ← ArrayOrder.Read.size "newArr" t
  let calls ← ArrayOrder.Read.count t
  return ⟨xs,.filter,.track n m,some .undef,.counts len calls⟩

end Read

def parse (t : Tokens) :=
  Read.freeze t <|> Read.each t <|> Read.someCall t <|> Read.size t <|> Read.sum t <|> Read.order t
end JsProof.Test262.ArrayLive
