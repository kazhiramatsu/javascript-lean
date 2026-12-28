import Test262ArrayCreatedRead

/-!
All postcondition slots refer to the actual destination name. Reject
changed operands, missing descriptor assertions and incomplete cleanup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCreated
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
open Compound.ArithmeticNumber (sum product quotient remainder)
namespace Read
open ArrayDelete.Read (location slots)
def different : Parts := [.word "assert",.dot,.word "notSameValue",.lp]

def repeated (x : String) (k : Nat) (t : Tokens) : Option Tokens := do
  let (i,t) ← location x t
  guard (decide (k = i))
  return t

def mutation (x : String) (t : Tokens) : Option Goal := do
  let (k,t) ← location x (← take (binding "tempVal") t)
  let t ← take [.semi] t
  if let some u := take [.word "delete"] t then
    let u ← repeated x k u
    let u ← endAssertion (← take ([.semi] ++ different ++ [.word "tempVal",.comma,
      .word "undefined"]) u)
    let u ← repeated x k (← take same u)
    let [] ← endAssertion (← take [.comma,.word "undefined"] u) | none
    return .remove k
  let (n,t) ← small (← take [.word "+="] (← repeated x k t))
  let t ← repeated x k (← take ([.semi] ++ different) t)
  let [] ← endAssertion (← take [.comma,.word "tempVal"] t) | none
  return .change k n

def flagCheck (name : String) : Reader Bool := fun t => do
  let (b,t) ← bool (← take (same ++ [.word "desc",.dot,.word name,.comma]) t)
  return (b,← endAssertion t)

def descriptor (x : String) (t : Tokens) : Option Goal := do
  let (n,t) ← small (← take [.word "assert",.lp,.word x,.dot,.word "length",.word ">"] t)
  let t ← endAssertion t
  let (i,t) ← small (← take (binding "desc" ++ [.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word x,.comma]) t)
  guard (decide (i < Arrays.maxLength))
  let (v,t) ← value (← take ([.rp,.semi] ++ same ++ [.word "desc",.dot,.word "value",.comma]) t)
  let (w,t) ← flagCheck "writable" (← endAssertion t)
  let (e,t) ← flagCheck "enumerable" t
  let (c,[]) ← flagCheck "configurable" t | none
  return .descriptor n i ⟨v,w,e,c⟩

def loop (x : String) (t : Tokens) : Option Goal := do
  let t ← take [.word "var",.word "prop",.semi,.word "var",.word "enumerable",.eq,
    .word "false",.semi,.word "for",.lp,.word "prop",.word "in",.word x,.rp,.lc,
    .word "if",.lp,.word x,.dot,.word "hasOwnProperty",.lp,.word "prop",.rp,.rp,.lc,
    .word "if",.lp,.word "prop"] t
  let (k,t) ← text (← eq3 t)
  let t ← take [.rp,.lc,.word "enumerable",.eq,.word "true",.semi,.rc,.rc,.rc] t
  let [] ← assertTrue "enumerable" t | none
  return .loop k

def positions (x : String) (t : Tokens) : Option Goal := do
  let (n,t) ← small (← take (same ++ [.word x,.dot,.word "length",.comma]) t)
  return .slots n (← slots x 12 (← endAssertion t))

def goal (x : String) (t : Tokens) :=
  mutation x t <|> descriptor x t <|> loop x t <|> positions x t

end Read

def parse (t : Tokens) : Option Program := do
  let (cb,t) ← Read.body t
  let ((input,m,x),t) ← Read.call t
  guard (m == .map || m == .filter)
  return ⟨cb,input,m,← Read.goal x t⟩
end JsProof.Test262.ArrayCreated
