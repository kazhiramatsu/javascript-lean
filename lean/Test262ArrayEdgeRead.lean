import Test262ArrayEdgeEdit

/-!
An abrupt reduceRight callback appends before throwing. The fallback
throw cannot satisfy the catch checks on the accumulator. Reject
line breaks after throw and return, even inside a block comment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEdge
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
open ArrayCallback (Event Executes)
open ArraySearch (limit)
open Compound.ArithmeticNumber (sum)

namespace Read

def throwing : Tokens → Option Tokens
  | ⟨.word "throw",_,_⟩::(v::t) => if v.line then none else some (v::t)
  | _ => none

def compare : Reader Pair := fun t => do
  let (n,t) ← small (← take [.word "assert",.dot,.word "compareArray",.lp,
    .word "acc",.lb] t)
  let (x,t) ← value (← take [.rb,.comma,.lb] t)
  let (k,t) ← near (← take [.comma] t)
  return (⟨n,x,k⟩,← endAssertion (← take [.rb] t))

def fold (t : Tokens) : Option Fold := do
  let (n,t) ← length (← head t)
  let (a,t) ← store near t
  let (b,t) ← store near t
  let t ← take (binding "accumulator" ++ [.word "function",.lp,.word "acc",.comma,
    .word "el",.comma,.word "index",.rp,.lc,.word "acc",.dot,.word "push",.lp,.lb,
    .word "el",.comma,.word "index",.rb,.rp,.semi,.word "if",.lp,.word "el"]) t
  let (d,t) ← value (← eq3 t)
  let t ← take [.word "acc",.semi,.rc] (← throwing (← take [.rp,.lc] t))
  let t ← take ([.word "acc",.semi,.rc,.semi,.word "try",.lc] ++ call "reduceRight" ++
    [.word "accumulator",.comma,.lb,.rb,.rp,.semi]) (← returned t)
  let (_,t) ← text (← take [.word "new",.word "Test262Error",.lp] (← throwing t))
  let t ← take ([.rp,.semi,.rc,.word "catch",.lp,.word "acc",.rp,.lc] ++ same ++
    [.word "acc",.dot,.word "length",.comma]) t
  let (size,t) ← small t
  let (x,t) ← compare (← endAssertion t)
  let (y,t) ← compare t
  let [] ← take [.rc] t | none
  return ⟨n,[a,b],d,size,[x,y]⟩

end Read

def parse (t : Tokens) : Option Program :=
  ((Read.copy t <|> Read.fill t <|> Read.push t).map Program.edit) <|>
    (Read.fold t).map Program.collect
end JsProof.Test262.ArrayEdge
