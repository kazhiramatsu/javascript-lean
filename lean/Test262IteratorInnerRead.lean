import Test262IteratorInnerArray
import Test262IteratorBoxCollect

/-!
Iterator-producing mapper forms. A repeated literal uses distinct
array and iterator paths. For a one-level identity pass, retain the
order and names of the poisoned inner members. Each fallback case
has its own symbol property, source and assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorInner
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

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive KeyName where
  | symbolic
  | next
  deriving Repr, Lean.ToExpr

def KeyName.key : KeyName → Key
  | .symbolic => iteratorKey
  | .next => nextKey

inductive Program where
  | repeatValues (source : Source) (array : Bool) (start : Number) (expected : List Datum)
  | identity (members : List KeyName)
  | fallback (g h : Source) (items : List IteratorFrom.Fallback)
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorFrom.Read (expected collect source close attempt)
open IteratorStream.Read (list)

def start := take [.word "iter",.eq,.word "g",.lp,.rp,.dot,.word "flatMap",.lp]
def openRepeat := take [.lp,.word "v",.comma,.word "count",.rp,.arrow,.lc]
def finalValues (t : Tokens) : Option (List Datum) := do
  let (xs,[]) ← expected (← take [.word "iter",.rp] (← collect t)) | none
  return xs

def loop : Reader Number := fun t => do
  let (n,t) ← number (← take [.word "let",.word "result",.eq,.lb,.rb,.semi,.word "for",.lp,
    .word "let",.word "i",.eq] t)
  let t ← take [.semi,.word "i",.word "<",.word "v",.semi,.word "++",.word "i",.rp,.lc,
    .word "result",.dot,.word "push",.lp,.word "v",.rp,.semi,.rc,.word "return",
    .word "result",.semi,.rc,.rp,.semi] t
  return (n,t)

def pair (x flag : String) := take [.word "return",.lc,.word "value",.colon,.word x,
  .comma,.word "done",.colon,.word flag,.comma,.rc,.semi]

def closure : Reader Number := fun t => do
  let (n,t) ← number (← take [.word "let",.word "i",.eq] t)
  let t ← take [.semi,.word "return",.lc,.word "next",.colon,.word "function",.lp,.rp,.lc,
    .word "if",.lp,.word "i",.word "<",.word "v",.rp,.lc,.word "++",.word "i",.semi] t
  let t ← take [.rc,.word "else",.lc] (← pair "v" "false" t)
  let t ← take [.rc,.rc,.comma,.rc,.semi,.rc,.rp,.semi] (← pair "undefined" "true" t)
  return (n,t)

def repeated (g : Source) (t : Tokens) : Option Program := do
  let t ← openRepeat (← start (← take [.word "let"] t))
  if let some (n,t) := loop t then
    return .repeatValues g true n (← finalValues t)
  let (n,t) ← closure t
  return .repeatValues g false n (← finalValues t)

def memberName : Reader KeyName := fun t => do
  if let some t := take [.lb,.word "Symbol",.dot,.word "iterator",.rb] t then
    return (.symbolic,t)
  return (.next,← take [.word "next"] t)

def member : Reader KeyName := fun t => do
  let (name,t) ← memberName (← take [.lc] t)
  let t ← take [.colon,.word "function",.lp,.rp,.lc,.word "throw",.word "new",
    .word "Test262Error",.lp,.rp,.semi,.rc,.comma,.rc] t
  return (name,t)

def depth (t : Tokens) : Option Program := do
  let (members,t) ← list member (← take [.word "let",.word "arr",.eq] t)
  let t ← take [.semi,.word "function",.word "*",.word "g",.lp,.rp,.lc,.word "yield"] t
  let ⟨_,_,false⟩::_ := t | none
  let t ← start (← take [.word "arr",.semi,.rc,.word "let"] t)
  let t ← collect (← take [.word "v",.arrow,.word "v",.rp,.semi] t)
  let [] ← close (← take [.word "iter",.rp,.comma,.word "arr"] t) | none
  return .identity members

def item : Reader IteratorFrom.Fallback := fun t => do
  let (v,t) ← datum (← take [.word "v",.arrow,.lc,.word "let",.word "n",.eq,.word "h",.lp,
    .rp,.semi,.word "return",.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.colon] (← start t))
  let t ← take [.comma,.word "next",.colon,.lp,.rp,.arrow,.word "n",.dot,.word "next",.lp,
    .rp,.comma,.rc,.semi,.rc,.rp,.semi] t
  if let some t := attempt "TypeError" t then
    let t ← close (← take [.word "iter",.dot,.word "next",.lp,.rp,.semi,.rc] t)
    return (⟨v,none⟩,t)
  let (xs,t) ← expected (← take [.word "iter",.rp] (← collect t))
  return (⟨v,some xs⟩,t)

def fallback (g : Source) (t : Tokens) : Option Program := do
  let (h,t) ← source "h" t
  let cases ← IteratorFrom.Read.items item (← take [.word "let"] t)
  guard (cases.any fun c => c.expected.isSome)
  return .fallback g h cases

end Read

def parse (t : Tokens) : Option Program := do
  if let some (g,t) := IteratorFrom.Read.source "g" t then
    Read.repeated g t <|> Read.fallback g t
  else Read.depth t
end JsProof.Test262.IteratorInner
