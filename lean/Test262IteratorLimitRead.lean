import Test262IteratorInnerLevels

/-!
Drop and take with primitive, array and ordinary object limits.
The getter source binds every access to the current result, the
captured value and the same outer array variable. No callback body
can contain additional statements or effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLimit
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
open IteratorInner (remember privateKey)
open IteratorBox.Driver (core driver)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Count where
  | plain (v : Number)
  | array (xs : List Datum)
  | method (key : String) (v : Datum)
  deriving Repr, Lean.ToExpr

structure Drop where
  first : Count
  second : Option Count
  value : Datum
  done : Datum
  deriving Repr, Lean.ToExpr

structure Watch where
  length : Number
  limit : Number
  before : Option (List Datum)
  value : Datum
  done : Datum
  after : List Datum
  deriving Repr, Lean.ToExpr

inductive Program where
  | drop (src : Source) (tests : List Drop)
  | take (src : Source) (tests : List (Count × List Datum))
  | watch (start : Number) (first second : Watch)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .drop .. => false
  | _ => true

namespace Read
open IteratorFrom.Read (check close expected compare collect source)
open IteratorStream.Read (checkStart list)

def count : Reader Count := fun t => do
  if let some (n,t) := number t then return (.plain n,t)
  if let some (xs,t) := list datum t then return (.array xs,t)
  let (x,t) ← word (← take [.lc] t)
  guard (x == "toString" || x == "valueOf")
  let (v,t) ← datum (← take [.colon,.word "function",.lp,.rp,.lc,.word "return"] t)
  let t ← take [.semi,.rc] t
  return (.method x v, ← take [.rc] t <|> take [.comma,.rc] t)

def dropCall : Reader Count := fun t => do
  let (n,t) ← count (← take [.dot,.word "drop",.lp] t)
  return (n,← take [.rp] t)

def block : Reader Drop := fun t => do
  let (n,t) ← dropCall (← take [.lc,.word "let",.word "iterator",.eq,.word "g",.lp,.rp,.semi,
    .word "let",.lc,.word "value",.comma,.word "done",.rc,.eq,.word "iterator"] t)
  let (m,t) := IteratorPlan.Read.optional dropCall t
  let (v,t) ← check "value" (← take [.dot,.word "next",.lp,.rp,.semi] t)
  let (d,t) ← check "done" t
  return (⟨n,m,v,d⟩,← take [.rc] t)

def array : Reader (Count × List Datum) := fun t => do
  let (n,t) ← count (← take [.word "g",.lp,.rp,.dot,.word "take",.lp] (← collect t))
  let (xs,t) ← expected (← take [.rp,.rp] t)
  return ((n,xs),t)

def remaining {α} (p : Reader α) : Nat → Tokens → Option (List α)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← p t
    return x :: (← remaining p n t)

def tests (t : Tokens) : Option Program := do
  let (g,t) ← source "g" t
  guard (!t.isEmpty)
  if let some ds := remaining block 8 t then return .drop g ds
  return .take g (← remaining array 8 t)

def log : Reader (List Datum) := fun t => do
  expected (← take [.word "valueGets"] (← compare t))

def resultField (x : String) : Reader Datum := fun t => do
  let (v,t) ← datum (← take [.word "result",.dot,.word x,.comma] (← checkStart t))
  return (v,← close t)

def trial (first : Bool) : Reader Watch := fun t => do
  let t ← if first then take [.word "let"] t
    else take [.word "valueGets",.eq,.lb,.rb,.semi] t
  let (l,t) ← number (← take [.word "iterator",.eq,.word "new",.word "TestIterator",.lp] t)
  let (n,t) ← number (← take [.rp,.dot,.word "drop",.lp] t)
  let (before,t) := IteratorPlan.Read.optional log (← take [.rp,.semi] t)
  let t ← if first then take [.word "let"] t else some t
  let (v,t) ← resultField "value" (← take [.word "result",.eq,.word "iterator",.dot,.word "next",
    .lp,.rp,.semi] t)
  let (d,t) ← resultField "done" t
  let (after,t) ← log t
  return (⟨l,n,before,v,d,after⟩,t)

def watch (t : Tokens) : Option Program := do
  let (n,t) ← number (← take [.word "let",.word "valueGets",.eq,.lb,.rb,.semi,.word "class",
    .word "TestIterator",.word "extends",.word "Iterator",.lc,.word "constructor",.lp,
    .word "length",.rp,.lc,.word "super",.lp,.rp,.semi,.word "this",.dot,.word "count",.eq] t)
  let t ← take [.semi,.word "this",.dot,.word "length",.eq,.word "length",.semi,.rc,.word "next",
    .lp,.rp,.lc,.word "let",.word "n",.eq,.word "++",.word "this",.dot,.word "count",.semi] t
  let t ← take [.word "if",.lp,.word "n",.word ">",.word "this",.dot,.word "length",.rp,.lc,
    .word "return",.lc,.word "done",.colon,.word "true",.comma,.word "value",.colon,
    .word "undefined",.comma,.rc,.semi,.rc] t
  let t ← take [.word "return",.lc,.word "done",.colon,.word "false",.comma,.word "get",
    .word "value",.lp,.rp,.lc,.word "valueGets",.dot,.word "push",.lp,.word "n",.rp,.semi,
    .word "return",.word "n",.semi,.rc,.comma,.rc,.semi,.rc,.rc] t
  let (first,t) ← trial true t
  let (second,[]) ← trial false t | none
  return .watch n first second

end Read

def parse (t : Tokens) := Read.tests t <|> Read.watch t
end JsProof.Test262.IteratorLimit
