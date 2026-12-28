import Test262IteratorNestedSyntax

/-!
Parse the order and body of each getter and action explicitly.
The throwing class has distinct counters for inner and outer calls.
A closed iterator is closed before its replacement method is stored.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorNested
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
open IteratorFrom (ObjectResult)
open IteratorInner (Mapper extend methodEffects)
open IteratorTrace (Action Member insert bump action)

namespace Read
open IteratorFrom.Read (source boolean)

def objectResult : Reader ObjectResult := fun t => do
  let (r,t) ← IteratorFrom.Read.result (← take [.word "return"] t)
  return (r,← take [.semi] t)

def actionStart (name : String) := take [.word name,.lp,.rp,.lc]

def closes (x : String) := take [.word "return",.lp,.rp,.lc,.word "++",
    .word x,.semi,.word "return",.lc,.rc,.semi,.rc]

def arrayReady : Reader Datum := fun t => do
  let (v,t) ← datum (← take [.rc,.semi,.word "let",.word "iterator",.eq,.lb] t)
  let t ← take [.rb,.dot,.word "values",.lp,.rp,.dot,.word "flatMap",.lp,
    .lp,.rp,.arrow,.word "innerIterator",.rp,.semi] t
  return (v,t)

def beginInner := take [.word "let",.word "innerIterator",.eq,.lc]

def finite (t : Tokens) : Option Program := do
  let (reads,t) ← counter "returnGets" t
  let (start,t) ← counter "count" t
  let (limit,t) ← number (← take [.word "if",.lp,.word "++",.word "count",.word ">"]
    (← actionStart "next" (← beginInner t)))
  let (stop,t) ← objectResult (← take [.rp,.lc] t)
  let (more,t) ← objectResult (← take [.rc] t)
  let t ← take [.rc,.comma,.word "get",.word "return",.lp,.rp,.lc,.word "++",
    .word "returnGets",.semi,.word "return",.word "function",.lp,.rp,.lc,
    .word "return",.lc,.rc,.semi,.rc,.semi,.rc,.comma] t
  let (v,t) ← arrayReady t
  tail "iterator" (.finite v reads start limit stop more) t

def getter (t : Tokens) : Option Program := do
  let (reads,t) ← counter "nextGets" t
  let (start,t) ← counter "count" t
  let (done,t) ← boolean (← take [.word "get",.word "next",.lp,.rp,.lc,.word "++",
    .word "nextGets",.semi,.word "return",.word "function",.lp,.rp,.lc,.word "return",
    .lc,.word "done",.colon] (← beginInner t))
  let (v,t) ← arrayReady (← take [.comma,.word "value",.colon,.word "++",.word "count",
    .comma,.rc,.semi,.rc,.semi,.rc,.comma] t)
  tail "iterator" (.getter v reads start done) t

def throws := take [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,.rc]

def abrupt (t : Tokens) : Option Program := do
  let (outside,t) ← counter "outerReturnCalls" t
  let (inside,t) ← counter "innerReturnCalls" t
  let (o,t) ← objectResult (← actionStart "next" (← take [.word "class",.word "TestIterator",
    .word "extends",.word "Iterator",.lc] t))
  let t ← closes "outerReturnCalls" (← take [.rc] t)
  let t ← take [.rc,.word "const",.word "innerIterator",.eq,.lc,.lb,.word "Symbol",
    .dot,.word "iterator",.rb,.lp,.rp,.lc,.word "return",.word "this",.semi,.rc,.comma] t
  let t ← closes "innerReturnCalls" (← take [.comma] (← throws (← actionStart "next" t)))
  let t ← take [.comma,.rc,.semi,.word "const",.word "iterator",.eq,.word "new",
    .word "TestIterator",.lp,.rp,.dot,.word "flatMap",.lp,.lp,.rp,.arrow,
    .word "innerIterator",.rp,.semi] t
  tail "iterator" (.raises outside inside o) t

def flatStart := take [.word "let",.word "iter",.eq,.word "g",.lp,.rp,.dot,
  .word "flatMap",.lp,.word "v",.arrow]

def closed (g : Source) (t : Tokens) : Option Program := do
  let t ← throws (← take [.word "let",.word "closed",.eq,.word "g",.lp,.rp,.semi,
    .word "closed",.dot,.word "return",.lp,.rp,.semi,.word "closed",.dot,.word "return",
    .eq,.word "function",.lp,.rp,.lc] t)
  let t ← take [.word "closed",.rp,.semi] (← flatStart (← take [.semi] t))
  tail "iter" (.closed g) t

def nonObject (g : Source) (t : Tokens) : Option Program := do
  let (n,t) ← counter "mapperCalls" (← take [.word "let",.word "iter",.eq,.word "g",.lp,.rp,.semi] t)
  let (v,t) ← datum (← take [.word "iter",.eq,.word "iter",.dot,.word "flatMap",.lp,.word "v",
    .arrow,.lc,.word "++",.word "mapperCalls",.semi,.word "return"] t)
  tail "iter" (.nonObject g n v) (← take [.semi,.rc,.rp,.semi] t)

def forwarded (t : Tokens) : Option Program := do
  let (n,t) ← counter "returnCount" t
  let (g,t) ← source "g" t
  let (r,t) ← objectResult (← actionStart "next" (← take [.lp,.lc] (← flatStart t)))
  let t ← closes "returnCount" (← take [.rc,.comma] t)
  tail "iter" (.forwarded g n r) (← take [.comma,.rc,.rp,.rp,.semi] t)

def generated (t : Tokens) : Option Program := do
  let (g,t) ← source "g" t
  closed g t <|> nonObject g t

end Read

def parse (t : Tokens) : Option Program :=
  Read.finite t <|> Read.getter t <|> Read.abrupt t <|> Read.generated t <|> Read.forwarded t
end JsProof.Test262.IteratorNested
