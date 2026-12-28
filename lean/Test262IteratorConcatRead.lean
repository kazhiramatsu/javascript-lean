import Test262IteratorConcatSyntax

/-!
Consume the complete outer Script. The single omission of a semicolon
admitted here is the end of a test object immediately before a new
let declaration separated by a line terminator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcat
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

namespace Read
open IteratorStream.Read (checkStart)
open IteratorFrom.Read (close result)
open IteratorPlan.Read (binding)

def completeObject : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | ⟨.word "let",pos,true⟩::t => some (⟨.word "let",pos,true⟩::t)
  | _ => none

def define : Reader Command := fun t => do
  let (b,t) := binding t
  if let some (x,t) := counterName t then
    let (n,t) ← number (← take [.eq] t)
    return (.counter b x n,← take [.semi] t)
  if let some (x,t) := sharedName t then
    let (r,t) ← result (← take [.eq] t)
    return (.object b x r,← take [.semi] t)
  if let some (x,t) := nextName t then
    let (o,t) ← literal (← take [.eq] t)
    return (.methods b x o,← completeObject t)
  if let some t := take [.word "iterable",.eq] t then
    let (x,t) ← wrapper t
    return (.iterable b x,← take [.semi] t)
  if let some (x,t) := localName t then
    let (r,t) ← target (← take [.eq] t)
    return (.assign b x r,← take [.semi] t)
  let (x,t) ← resultName t
  let (q,t) ← query (← take [.eq] t)
  return (.request q (some (b,x)) none,t)

def same : Reader Command := fun t => do
  let t ← checkStart t
  if let some (x,t) := counterName t then
    let (d,t) ← datum (← take [.comma] t)
    return (.same x none d,← close t)
  let (x,t) ← resultName t
  let (k,t) ← word (← take [.dot] t)
  guard (k == "value" || k == "done")
  let (d,t) ← datum (← take [.comma] t)
  return (.same x (some k) d,← close t)

def different : Reader Command := fun t => do
  let (x,t) ← resultName (← take [.word "assert",.dot,.word "notSameValue",.lp] t)
  let (y,t) ← sharedName (← take [.comma] t)
  return (.different x y,← close t)

def call : Reader Command := fun t => do
  if let some (q,t) := query t then return (.request q none none,t)
  let (e,t) ← IteratorPlan.Read.error (← take [.word "assert",.dot,.word "throws",.lp] t)
  let (q,t) ← query (← take [.comma,.word "function",.lp,.rp,.lc] t)
  return (.request q none (some e),← close (← take [.rc] t))

def command : Reader Command := fun t => do
  if let some t := take [.word "class",.word "ReturnCalledError",.word "extends",.word "Error",
      .lc,.rc,.word "class",.word "ValueGetterError",.word "extends",.word "Error",.lc,.rc] t then
    return (.classes,t)
  if let some t := take [.word "let",.word "iterator",.semi] t then
    return (.uninitialized,t)
  same t <|> different t <|> define t <|> call t

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← command t
    return x :: (← commands n t)
end Read

def parse (t : Tokens) : Option Program := do
  let commands ← Read.commands 40 t
  guard (commands.any fun c => match c with | .request .. => true | _ => false)
  return ⟨commands⟩
end JsProof.Test262.IteratorConcat
