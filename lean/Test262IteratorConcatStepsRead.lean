import Test262IteratorConcatStepsSyntax

/-!
Read the full factory and checking function before the concrete
invocations. The returnCalls snapshot is taken after the second next
and before return, never at iterator creation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatSteps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session initial installed begin ask)
open IteratorConcat (Payload)
open IteratorInner (privateKey remember)
open IteratorFrom (each each_iff Executed)

namespace Read
open IteratorFrom.Read (result close)
open IteratorPlan.Read (endObject)
open IteratorStream.Read (checkStart)
open IteratorConcat.Read (concat)

def counts : Reader Counts := fun t => do
  let (n,t) ← number (← take [.word "const",.word "calls",.eq,.lc,.word "nextCalls",.colon] t)
  let (r,t) ← number (← take [.comma,.word "returnCalls",.colon] t)
  let (o,t) ← number (← take [.comma,.word "openCalls",.colon] t)
  return (⟨n,r,o⟩,← take [.semi] (← endObject t))

def first (t : Tokens) : Option Tokens := do
  let t ← slot (← take [.word "const",.word "iterable",.eq,.lc] t)
  let t ← take [.word "return",.lc,.word "next",.lp,.rp,.lc,.word "++",.word "calls",.dot,
    .word "nextCalls",.semi,.word "return",.word "next",.lp,.rp,.semi,.rc,.comma] t
  let t ← returned (← take [.word "calls",.dot,.word "returnCalls"] (← returnFunction t))
  let t ← endObject (← take [.semi,.rc] (← endObject t))
  take [.semi] t

def later : Reader ObjectResult := fun t => do
  let t ← slot (← take [.word "const",.word "laterIterable",.eq,.lc] t)
  let (r,t) ← result (← take [.word "++",.word "calls",.dot,.word "openCalls",.semi,
    .word "return",.lc,.word "next",.lp,.rp,.lc,.word "return"] t)
  let t ← endObject (← take [.semi,.rc] t)
  let t ← endObject (← take [.semi,.rc] t)
  let t ← concat (← take [.semi,.word "return",.lc,.word "calls",.comma,.word "iterator",.colon] t)
  let t ← endObject (← take [.word "iterable",.comma,.word "laterIterable",.rp] t)
  return (r,← take [.semi,.rc] t)

def output (x action : String) : Reader Expected := fun t => do
  pair x (← take [.word "const",.word x,.eq,.word "concat",.dot,.word "iterator",.dot,
    .word action,.lp,.rp,.semi] t)

def calls (k : String) :=
  take [.word "concat",.dot,.word "calls",.dot,.word k]

def expected (k : String) : Reader Datum := fun t => do
  let (d,t) ← datum (← take [.comma] (← calls k (← checkStart t)))
  return (d,← close t)

def check : Reader Observations := fun t => do
  let t ← take [.word "function",.word "assertCompleted",.lp,.word "concat",.rp,.lc] t
  let (a,t) ← output "resultAfterThrow" "next" t
  let (n,t) ← expected "nextCalls" t
  let (o,t) ← expected "openCalls" t
  let t ← calls "returnCalls" (← take [.word "const",.word "returnCallsBefore",.eq] t)
  let (b,t) ← output "resultAfterReturn" "return" (← take [.semi] t)
  let t ← calls "returnCalls" (← checkStart t)
  let t ← close (← take [.comma,.word "returnCallsBefore"] t)
  return (⟨a,n,o,b⟩,← take [.rc] t)

def abrupt (t : Tokens) : Option Program := do
  let (n,t) ← counts (← start t)
  let (r,t) ← later (← first t)
  let (q,t) ← check t
  return .abrupt n r q (← trials true t)
end Read

def parse (t : Tokens) := Read.abrupt t <|> Read.counted t <|> Read.without t
end JsProof.Test262.IteratorConcatSteps
