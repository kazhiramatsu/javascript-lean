import ObjectIteratorWrapper
import Test262IteratorAccessGetter
import Test262IteratorShapeNewTarget
import Test262IteratorStreamConsume
import ObjectStringIterator

/-!
The source distinguishes direct calls, inherited calls, iterator
records made from bare objects and captured getter closures, identity
observations and the three views of a non-callable iterator property.
A static assertion form has a single meaning in both Script modes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open IteratorShape (ordinary fromId functionProto)
open Iteration (Record)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Input where
  | literal (v : Datum)
  | freshSymbol
  | array (xs : List Datum)
  | string (s : Text)
  deriving Repr, Lean.ToExpr

structure Conversion where
  input : Input
  fails : Bool
  deriving Repr, Lean.ToExpr

structure Comparison where
  input : Input
  values : List Datum
  deriving Repr, Lean.ToExpr

structure Counters where
  gets : Number
  calls : Number
  deriving Repr, Lean.ToExpr

structure Counted where
  start : Counters
  generated : Source
  before : Counters
  after : Counters
  endAt : Counters
  deriving Repr, Lean.ToExpr

structure ObjectResult where
  done : Bool
  value : Datum
  deriving Repr, Lean.ToExpr

structure Arity where
  output : ObjectResult
  arguments : List Datum
  expected : Number
  deriving Repr, Lean.ToExpr

structure Observed where
  doneLabel : Text
  valueLabel : Text
  output : ObjectResult
  reads : List Datum
  primitive : Datum
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Fallback where
  symbol : Datum
  expected : Option (List Datum)
  deriving Repr, Lean.ToExpr

inductive Program where
  | callable (g : Source) (receiver : Datum)
  | convert (items : List Conversion)
  | compare (items : List Comparison)
  | count (c : Counted)
  | throwing
  | returns (expected : ObjectResult)
  | inherits (result : ObjectResult) (g : Source)
  | forwards (g : Source) (values : List Datum)
  | arity (next leave : Arity)
  | through (q : Observed)
  | fallback (body : Source) (tests : List Fallback)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .compare _ | .forwards .. | .through _ | .fallback .. => true
  | _ => false

namespace Read

open IteratorStream.Read (checkStart list)

def close (t : Tokens) : Option Tokens := do
  if let some t := take [.comma] t then
    let (_,t) ← text t
    return ← take [.rp,.semi] t
  take [.rp,.semi] t

def source (x : String) : Reader Source := fun t => do
  IteratorStream.Read.body (← take [.word "function",.word "*",.word x,.lp,.rp,.lc] t)

def fromCall := take [.word "Iterator",.dot,.word "from",.lp]

def attempt (name : String) := take [.word "assert",.dot,.word "throws",.lp,.word name,.comma,
    .word "function",.lp,.rp,.lc]

def check (name : String) : Reader Datum := fun t => do
  let (v,t) ← datum (← take [.word name,.comma] (← checkStart t))
  return (v,← close t)

def count (name : String) : Reader Number := fun t => do
  let (.number n,t) ← check name t | none
  return (n,t)

def boolean : Reader Bool := fun t => do
  let (.flag v,t) ← datum t | none
  return (v,t)

def result : Reader ObjectResult := fun t => do
  let (d,t) ← boolean (← take [.lc,.word "done",.colon] t)
  let (v,t) ← datum (← take [.comma,.word "value",.colon] t)
  return (⟨d,v⟩,← (take [.rc] t <|> take [.comma,.rc] t))

def compare := take [.word "assert",.dot,.word "compareArray",.lp]
def collect (t : Tokens) : Option Tokens := do
  take [.word "Array",.dot,.word "from",.lp] (← compare t)

def expected : Reader (List Datum) := fun t => do
  let (xs,t) ← list datum (← take [.comma] t)
  return (xs,← close t)

def input : Reader Input := fun t => do
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.freshSymbol,t)
  if let some t := take [.word "new",.word "String",.lp] t then
    let (s,t) ← text t
    return (.string s,← take [.rp] t)
  if let some (xs,t) := list datum t then return (.array xs,t)
  let (v,t) ← datum t
  return (.literal v,t)

def conversion : Reader Conversion := fun t => do
  let test := attempt "TypeError" t
  let (v,t) ← input (← fromCall (test.getD t))
  let t ← take [.rp,.semi] t
  if test.isSome then return (⟨v,true⟩,← close (← take [.rc] t))
  return (⟨v,false⟩,t)

def comparison : Reader Comparison := fun t => do
  let (v,t) ← input (← fromCall (← collect t))
  let (xs,t) ← expected (← take [.rp,.rp] t)
  return (⟨v,xs⟩,t)

def many (p : Reader α) : Nat → Tokens → Option (List α)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← p t
    return x::(← many p n t)

def items (p : Reader α) (t : Tokens) : Option (List α) := do
  let x::xs ← many p 12 t | none
  return x::xs

def callable (t : Tokens) : Option Program := do
  let (g,t) ← source "g" t
  let t ← take [.word "g",.lp,.rp,.rp,.semi,.word "Iterator",.dot,.word "from",.dot,
    .word "call",.lp] (← fromCall t)
  let (v,t) ← datum t
  let [] ← take [.comma,.word "g",.lp,.rp,.rp,.semi] t | none
  return .callable g v

def counters : Reader Counters := fun t => do
  let (n,t) ← count "nextGets" t
  let (m,t) ← count "nextCalls" t
  return (⟨n,m⟩,t)

def counted (t : Tokens) : Option Program := do
  let (n,t) ← KeyedTable.Read.number (← take [.word "let",.word "nextGets",.eq] t)
  let (m,t) ← KeyedTable.Read.number (← take [.semi,.word "let",.word "nextCalls",.eq] t)
  let (.generated body,t) ← IteratorAccess.Read.generated (← take [.semi,.word "class",
    .word "CountingIterator",.lc,.word "get",.word "next",.lp,.rp,.lc,.word "++",
    .word "nextGets",.semi] t) | none
  let (before,t) ← counters (← take [.rc,.rc,.word "let",.word "iterator",.eq,.word "new",
    .word "CountingIterator",.lp,.rp,.semi] t)
  let t ← fromCall (← take [.word "iterator",.eq] t)
  let (after,t) ← counters (← take [.word "iterator",.rp,.semi] t)
  let (endAt,[]) ← counters (← take [.word "iterator",.dot,.word "toArray",.lp,.rp,.semi] t) | none
  return .count ⟨⟨n,m⟩,body,before,after,endAt⟩

def throwing (t : Tokens) : Option Program := do
  let t ← take [.word "class",.word "ThrowingIterator",.lc,.word "get",.word "next",.lp,.rp,.lc,
    .word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.word "let",
    .word "iterator",.eq,.word "new",.word "ThrowingIterator",.lp,.rp,.semi] t
  let [] ← close (← take [.word "iterator",.rp,.semi,.rc] (← fromCall (← attempt "Test262Error" t)))
    | none
  return .throwing

end Read
end JsProof.Test262.IteratorFrom
