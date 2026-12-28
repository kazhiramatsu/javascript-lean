import Test262ArrayZeroSyntax

/-!
Include empty and singleton literals under the same evaluation
rules. The type and access assertions are retained independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayZero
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
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayInherited (spawn child ctor lookup)
namespace Read

def emptyFilter (t : Tokens) : Option Program := do
  let t ← take (cb ++ binding "a" ++ [.lb,.rb,.dot,.word "filter",.lp,.word "cb",.rp,.semi]) t
  let n ← sizeClaim "a" (← isArray "a" t)
  return ⟨.literal [],.filter,none,.empty,.arrayLength true n⟩

def emptyEach (t : Tokens) : Option Program := do
  let (start,t) ← initBool "accessed" t
  let (newFlag,t) ← bool (← take (header false ++ [.word "accessed",.eq]) t)
  let t ← take ([.semi,.rc] ++ binding "result" ++ [.lb,.rb,.dot,.word "forEach",.lp,
    .word "callbackfn",.rp,.semi] ++ same ++ [.word "typeof",.word "result",.comma]) t
  let (name,t) ← text t
  let (want,t) ← bool (← take (same ++ [.word "accessed",.comma]) (← endAssertion t))
  let [] ← endAssertion t | none
  return ⟨.literal [],.forEach,some start,.mark newFlag,.marker name want⟩

def emptyMap (t : Tokens) : Option Program := do
  let (d,t) ← value (← take (binding "newArr" ++ [.lb]) t)
  let t ← take [.rb,.dot,.word "map",.lp,.word "function",.lp,.rp,.lc,.rc,.rp,.semi] t
  let [] ← isArray "newArr" t | none
  return ⟨.literal [some d],.map,none,.empty,.array⟩

def someObject (t : Tokens) : Option Program := do
  let t ← returned (← take (header false) t)
  let (n,t) ← small (← take [.word "new",.word "Array",.lp] t)
  let (d,t) ← value (← take [.rp,.semi,.rc,.word "assert",.lp,.lb] t)
  let [] ← endAssertion (← take [.rb,.dot,.word "some",.lp,.word "callbackfn",.rp] t) | none
  return ⟨.literal [some d],.someOf,none,.allocate n,.truth⟩

end Read

def parse (t : Tokens) :=
  Read.explicitObject t <|> Read.inheritedObject t <|> Read.emptyFilter t <|>
  Read.emptyEach t <|> Read.emptyMap t <|> Read.someObject t
end JsProof.Test262.ArrayZero
