import Test262ArrayDeleteRead

/-!
Decode prior deletions, right-to-left assignments and the isolated
try/finally block. Require matching names and the same cleanup index.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayDelete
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
namespace Read

def each (t : Tokens) : Option Program := do
  let (n,t) ← initCount t
  let (cb,t) ← body "arr" false true t
  let proto := parentWrite t
  let (xs,t) ← declaration "arr" ((proto.map Prod.snd).getD t)
  let t ← maybeEnd (← take [.word "arr",.dot,.word "forEach",.lp,.word "callbackfn",.rp] t)
  let tail := match proto with
    | some ((k,_),_) => clean k t
    | none => some t
  return ⟨.items xs,proto.map Prod.fst,[],some n,cb,.forEach,.count (← countCheck (← tail))⟩

def chained : Reader Input := fun t => do
  let (n,t) ← small (← take (binding "arr" ++ [.word "new",.word "Array",.lp]) t)
  let (a,t) ← location "arr" (← take [.rp,.semi] t)
  let (b,t) ← location "arr" (← take [.eq] t)
  guard (decide (n ≤ 16 ∧ a < n ∧ b < n))
  let (x,t) ← value (← take [.eq] t)
  return (.chain n a b x,← take [.semi] t)

def assigned (t : Tokens) : Option Program := do
  let (n,t) ← initCount t
  let (cb,t) ← body "arr" true true t
  let (xs,t) ← chained t
  let (m,t) ← foldCall (← take same t)
  let (x,t) ← value (← take [.comma] t)
  let k ← countCheck (← endAssertion t)
  return ⟨xs,none,[],some n,cb,m,.resultCount x k⟩

def empty (t : Tokens) : Option Program := do
  let (cb,t) ← body "arr" true false t
  let (xs,t) ← declaration "arr" t
  let (ks,t) ← deletes "arr" 12 t
  let (m,t) ← foldCall (← take (ArrayPrepare.Read.raises "TypeError") t)
  let [] ← ArrayPrepare.Read.endRaises t | none
  return ⟨.items xs,none,ks,none,cb,m,.noSeed⟩

def inherited (t : Tokens) : Option Program := do
  let (xs,t) ← declaration "arr" t
  let (slot,t) ← parentWrite (← take [.word "try",.lc] t)
  let (name,t) ← word (← take [.word "arr",.dot] t)
  let m ← method name
  guard m.folds
  let t ← take [.lp,.word "function",.lp,.rp,.lc,.rc,.rp,.semi,.rc,.word "finally",.lc] t
  let [] ← take [.rc] (← clean slot.1 t) | none
  return ⟨.items xs,some slot,[],none,⟨[],.empty⟩,m,.completion⟩

end Read

def parse (t : Tokens) := Read.inherited t <|> Read.each t <|> Read.assigned t <|>
  Read.empty t <|> Read.compare "arr" t <|> Read.compare "srcArr" t
end JsProof.Test262.ArrayDelete
