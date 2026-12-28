import Test262IteratorInnerLevels

/-!
Filter, forEach and reduce scripts with callback and traversal
effects. Mixed literals distinguish primitive values, fresh symbols,
plain objects, arrays and functions by construction. The reducer
reads the preceding array element and the final length separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCounter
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

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Item where
  | literal (value : Datum)
  | symbol
  | object
  | array
  | arrow
  deriving Repr, Lean.ToExpr

structure Filter where
  source : Source
  calls : Number
  test : Datum
  start : Number
  observed : Datum
  value : Datum
  done : Datum
  deriving Repr, Lean.ToExpr

inductive Program where
  | filter (test : Filter)
  | effects (source : Source) (xs : List Datum)
  | reduce (items : List Item) (start : Number)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .effects .. => true
  | _ => false

namespace Read
open IteratorFrom.Read (check close expected compare source)
open IteratorStream.Read (checkStart list)

def filter (t : Tokens) : Option Program := do
  let (g,t) ← source "g" t
  let (n,t) ← number (← take [.word "let",.word "iterator",.eq,.word "g",.lp,.rp,.semi,
    .word "let",.word "predicateCalls",.eq] t)
  let (v,t) ← datum (← take [.semi,.word "iterator",.eq,.word "iterator",.dot,.word "filter",
    .lp,.word "value",.arrow,.lc,.word "++",.word "predicateCalls",.semi,
    .word "return",.word "value",.word "!=="] t)
  let (m,t) ← number (← take [.semi,.rc,.rp,.semi,.word "let",.word "resultCount",.eq] t)
  let t ← checkStart (← take [.semi,.word "for",.lp,.word "let",.word "value",.word "of",
    .word "iterator",.rp,.lc,.word "++",.word "resultCount",.semi] t)
  let (total,t) ← check "resultCount" (← take [.rc] (← close (← take [.word "value",
    .comma,.word "resultCount"] t)))
  let (value,t) ← check "value" (← take [.word "let",.lc,.word "value",.comma,.word "done",
    .rc,.eq,.word "iterator",.dot,.word "next",.lp,.rp,.semi] t)
  let (done,[]) ← check "done" t | none
  return .filter ⟨g,n,v,m,total,value,done⟩

def effects (t : Tokens) : Option Program := do
  let (g,t) ← source "g" (← take [.word "let",.word "effects",.eq,.lb,.rb,.semi] t)
  let t ← take [.word "g",.lp,.rp,.dot,.word "forEach",.lp,.lp,.word "value",.comma,
    .word "count",.rp,.arrow,.lc,.word "effects",.dot,.word "push",.lp,.word "value",
    .comma,.word "count",.rp,.semi,.rc,.rp,.semi] t
  let (xs,[]) ← expected (← take [.word "effects"] (← compare t)) | none
  return .effects g xs

def item : Reader Item := fun t => do
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.symbol,t)
  if let some t := take [.lc,.rc] t then return (.object,t)
  if let some t := take [.lb,.rb] t then return (.array,t)
  if let some t := take [.lp,.rp,.arrow,.lc,.rc] t then return (.arrow,t)
  let (d,t) ← datum t
  return (.literal d,t)

def reduce (t : Tokens) : Option Program := do
  let (xs,t) ← list item (← take [.word "const",.word "values",.eq] t)
  let (start,t) ← number (← take [.semi,.word "let",.word "iter",.eq,.word "values",.lb,
    .word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.semi,.word "let",.word "assertionCount",.eq] t)
  let t ← take [.semi,.word "let",.word "initialValue",.eq,.lc,.rc,.semi,.word "let",
    .word "result",.eq,.word "iter",.dot,.word "reduce",.lp,.lp,.word "memo",.comma,
    .word "v",.comma,.word "count",.rp,.arrow,.lc,.word "if",.lp,.word "count"] t
  let ⟨.equal false false,_,_⟩::t := t | none
  let t ← checkStart (← take [.decimal 0,.rp,.lc] t)
  let t ← close (← take [.word "memo",.comma,.word "initialValue"] t)
  let t ← checkStart (← take [.rc,.word "else",.lc] t)
  let t ← close (← take [.word "memo",.comma,.word "values",.lb,.word "count",.minus,
    .decimal 1,.rb] t)
  let t ← checkStart (← take [.rc,.word "++",.word "assertionCount",.semi,.word "return",
    .word "v",.semi,.rc,.comma,.word "initialValue",.rp,.semi] t)
  let t ← close (← take [.word "result",.comma,.word "values",.lb,.word "values",.dot,
    .word "length",.minus,.decimal 1,.rb] t)
  let [] ← close (← take [.word "assertionCount",.comma,.word "values",.dot,.word "length"]
    (← checkStart t)) | none
  return .reduce xs start

end Read

def parse (t : Tokens) := Read.filter t <|> Read.effects t <|> Read.reduce t
end JsProof.Test262.IteratorCounter
