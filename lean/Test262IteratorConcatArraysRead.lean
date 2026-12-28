import Test262IteratorConcat

/-!
Comparisons against a source array or the result of Array.prototype.concat,
getter counts around a spread, opening-order checks and an Array.from
loop that must not read the value after seeing done.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatArrays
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
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorConcat.lexAll

inductive Input where
  | one (xs : List Datum)
  | many (xs : List (List Datum))
  deriving Repr, Lean.ToExpr

structure Loop where
  source : Input
  live : Datum
  finalDone : Datum
  finalValue : Datum
  deriving Repr, Lean.ToExpr

structure Pair where
  gets : Number
  calls : Number
  deriving Repr, Lean.ToExpr

structure Checked where
  initial : Pair
  array : List Datum
  before : Pair
  acquired : Pair
  exhausted : Pair
  deriving Repr, Lean.ToExpr

structure Logged where
  label : Datum
  values : List Datum
  deriving Repr, Lean.ToExpr

structure After where
  done : Datum
  value : Datum
  log : List Datum
  deriving Repr, Lean.ToExpr

structure Order where
  first : Logged
  last : Logged
  initial : List Datum
  before : After
  after : After
  deriving Repr, Lean.ToExpr

inductive Program where
  | loop (data : Loop)
  | counts (data : Checked)
  | order (data : Order)
  | done (start : Number) (copies : Nat) (expected : Datum)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .counts .. | .order .. => true
  | _ => false

namespace Read
open IteratorConcat.Read (concat)
open IteratorFrom.Read (compare expected check close count)
open IteratorStream.Read (list checkStart commaList)
open IteratorPlan.Read (endObject)

def input : Reader Input := fun t => do
  if let some t := take [.word "let",.word "array",.eq] t then
    let (xs,t) ← list datum t
    let t ← concat (← take [.semi,.word "let",.word "iterator",.eq] t)
    return (.one xs,← take [.word "array",.rp,.semi] t)
  let (xss,t) ← list (list datum) (← take [.word "let",.word "iterables",.eq] t)
  let t ← concat (← take [.semi,.word "let",.word "iterator",.eq] t)
  let t ← take [.word "...",.word "iterables",.rp,.semi,.word "let",.word "array",.eq,
    .lb,.rb,.dot,.word "concat",.lp,.word "...",.word "iterables",.rp,.semi] t
  return (.many xss,t)

def field (k : String) (t : Tokens) : Option Tokens := do
  take [.word "iterResult",.dot,.word k,.comma] (← checkStart t)

def next := take [.word "iterResult",.eq,.word "iterator",.dot,.word "next",.lp,.rp,.semi]

def result (k : String) : Reader Datum := fun t => do
  let (d,t) ← datum (← field k t)
  return (d,← close t)

def loop (t : Tokens) : Option Program := do
  let (src,t) ← input t
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi,.word "i",
    .word "<",.word "array",.dot,.word "length",.semi,.word "i"] t
  let ⟨.word "++",_,false⟩::t := t | none
  let (live,t) ← result "done" (← next (← take [.rp,.lc,.word "let"] t))
  let t ← close (← take [.word "array",.lb,.word "i",.rb] (← field "value" t))
  let (stop,t) ← result "done" (← next (← take [.rc,.word "let"] t))
  let (v,[]) ← result "value" t | none
  return .loop ⟨src,live,stop,v⟩

def countPair : Reader Pair := fun t => do
  let (n,t) ← count "iteratorGets" t
  let (m,t) ← count "iteratorCalls" t
  return (⟨n,m⟩,t)

def initializer (x : String) : Reader Number := fun t => do
  let (n,t) ← number (← take [.word "let",.word x,.eq] t)
  return (n,← take [.semi] t)

def slot := take [.lb,.word "Symbol",.dot,.word "iterator",.rb]
def iterate (t : Tokens) : Option Tokens := do take [.lp,.rp,.semi] (← slot t)

def counts (t : Tokens) : Option Program := do
  let (n,t) ← initializer "iteratorGets" t
  let (m,t) ← initializer "iteratorCalls" t
  let (xs,t) ← list datum (← take [.word "let",.word "array",.eq] t)
  let t ← slot (← take [.semi,.word "class",.word "CountingIterable",.lc,.word "get"] t)
  let t ← iterate (← take [.lp,.rp,.lc,.word "++",.word "iteratorGets",.semi,.word "return",
    .word "function",.lp,.rp,.lc,.word "++",.word "iteratorCalls",.semi,.word "return",
    .word "array"] t)
  let (a,t) ← countPair (← take [.rc,.semi,.rc,.rc,.word "let",.word "iterable",.eq,
    .word "new",.word "CountingIterable",.lp,.rp,.semi] t)
  let t ← concat (← take [.word "let",.word "iter",.eq] t)
  let (b,t) ← countPair (← take [.word "iterable",.rp,.semi] t)
  let (c,t) ← countPair (← take [.word "let",.word "result",.eq,.lb,.word "...",.word "iter",
    .rb,.semi] t)
  let [] ← close (← take [.word "result",.comma,.word "array"] (← compare t)) | none
  return .counts ⟨⟨n,m⟩,xs,a,b,c⟩

def logged (name : String) : Reader Logged := fun t => do
  let t ← slot (← take [.word "let",.word name,.eq,.lc] t)
  let (v,t) ← datum (← take [.lp,.rp,.lc,.word "calledIterator",.dot,.word "push",.lp] t)
  let (xs,t) ← list datum (← take [.rp,.semi,.word "return"] t)
  let t ← endObject (← take [.rc] (← iterate t))
  return (⟨v,xs⟩,← take [.semi] t)

def log : Reader (List Datum) := fun t => do
  expected (← take [.word "calledIterator"] (← compare t))

def after : Reader After := fun t => do
  let (d,t) ← result "done" (← next t)
  let (v,t) ← result "value" t
  let (xs,t) ← log t
  return (⟨d,v,xs⟩,t)

def order (t : Tokens) : Option Program := do
  let (a,t) ← logged "iterable1" (← take [.word "let",.word "calledIterator",.eq,.lb,.rb,.semi] t)
  let (b,t) ← logged "iterable2" t
  let t ← concat (← take [.word "let",.word "iterator",.eq] t)
  let (before,t) ← log (← take [.word "iterable1",.comma,.word "iterable2",.rp,.semi] t)
  let (x,t) ← after (← take [.word "let"] t)
  let (y,[]) ← after t | none
  return .order ⟨a,b,before,x,y⟩

def refIter : Reader Unit := fun t => do return ((),← take [.word "iter"] t)

def done (t : Tokens) : Option Program := do
  let (n,t) ← initializer "valueAccesses" t
  let t ← slot (← take [.word "let",.word "iter",.eq,.lc] t)
  let t ← take [.lp,.rp,.lc,.word "return",.lc,.word "next",.lp,.rp,.lc,.word "return",.lc,
    .word "get",.word "value",.lp,.rp,.lc,.word "++",.word "valueAccesses",.semi,.rc,.comma,
    .word "done",.colon,.word "true"] t
  let t ← endObject (← take [.semi,.rc] (← endObject t))
  let t ← endObject (← take [.semi,.rc] t)
  let t ← concat (← take [.semi,.word "Array",.dot,.word "from",.lp] t)
  let (args,t) ← commaList refIter .rp 12 t
  let (v,[]) ← check "valueAccesses" (← take [.rp,.semi] t) | none
  return .done n args.length v
end Read

def parse (t : Tokens) := Read.loop t <|> Read.counts t <|> Read.order t <|> Read.done t
end JsProof.Test262.IteratorConcatArrays
