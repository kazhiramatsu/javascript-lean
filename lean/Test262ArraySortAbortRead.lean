import Test262ArraySortAbortSyntax

/-!
A third-comparison catch must log exception.message. Reuse the
inherited-accessor parser for each observation, including in and
hasOwnProperty as distinct checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortAbort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get methodId)
open ArrayPrepare (callId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed Large active trace)
open TypedArrays.Order (Query)
open IteratorCells.Read (value elements)
open ArraySortHooks.Read (pushLog observations)

namespace Read

def abort (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "let",.word "count",.eq,.decimal 0,.semi,.word "try",.lc,
    .word "array",.dot,.word "sort",.lp,.lp,.word "a",.comma,.word "b",.rp,.arrow,.lc] t
  let t ← eq3 (← take [.word "if",.lp,.word "++",.word "count"] t)
  let (message,t) ← text (← take [.decimal 3,.rp,.lc,.word "throw",.word "new",
    .word "Error",.lp] t)
  let t ← returned (← take [.rp,.semi,.rc] t)
  let t ← take [.word "b",.minus,.word "a",.semi,.rc,.rp,.semi,.rc] t
  let t ← take ([.word "catch",.lp,.word "exception",.rp,.lc] ++ pushLog) t
  return (message,← take [.word "exception",.dot,.word "message",.rp,.semi,.rc] t)

def inherited (t : Tokens) : Option Program := do
  let (name,t) ← text (← take [.word "const",.word "logs",.eq,.lb,.rb,.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "Object",.dot,
    .word "prototype",.comma] t)
  let (label,t) ← text (← take ([.comma,.lc,.word "get",.lp,.rp,.lc] ++ pushLog) t)
  let (v,t) ← value (← returned (← take [.rp,.semi] t))
  let (s,t) ← word (← take ([.semi,.rc,.comma,.word "set",.lp,.word "v",.rp,.lc] ++
    pushLog) t)
  let '`'::pre := bytes s | none
  let (xs,t) ← elements 40 (← take [.rp,.semi,.rc,.rc,.rp,.semi,
    .word "const",.word "array",.eq,.lb] t)
  let (message,t) ← abort (← take [.semi] t)
  let checks ← observations 40 t
  return .inherited ⟨name,label,v,pre.map Char.toNat,xs,checks⟩ message

end Read

def parse : Tokens → Option Program
  | t@(⟨.word "assert",_,_⟩::_) => Read.direct t
  | t@(⟨.word "const",_,_⟩::_) => Read.inherited t
  | t@(⟨.word "var",_,_⟩::⟨.word "getCalls",_,_⟩::_) => Read.observers t
  | t => Read.repeated t
end JsProof.Test262.ArraySortAbort
