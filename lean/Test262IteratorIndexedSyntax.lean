import ObjectIteratorIndexedData
import ObjectIteratorAppend
import Test262IteratorFromSyntax
import Test262ArrayIteratorStart

/-!
Array iterator creation and requests. Keep the symbol and named
method calls separate in the program, even though the initial
functions selected by values and @@iterator are identical.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorIndexed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Method where
  | entries | values | keys | symbol
  deriving Repr, Lean.ToExpr

def Method.kind : Method → Indexed.Kind
  | .entries => .entry
  | .keys => .key
  | .values | .symbol => .value

def Method.property : Method → Key
  | .entries => key "entries"
  | .keys => key "keys"
  | .values => key "values"
  | .symbol => iteratorKey

inductive Field where
  | done | value | length | item (index : Nat)
  deriving Repr, Lean.ToExpr

inductive Command where
  | next (store : Bool)
  | push (value : Datum)
  | check (field : Field) (expected : Datum)
  deriving Repr, Lean.ToExpr

inductive Program where
  | iterate (xs : List Datum) (m : Method) (body : List Command)
  | child (xs : List Datum) (m : Method)
  | prototype (obj : Option Datum) (m : Method)
  | fails (cases : List (Method × Datum))
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open IteratorPlan.Read (count)

def wellKnown := take [.lb,.word "Symbol",.dot,.word "iterator",.rb]

def method : Reader Method := fun t => do
  if let some t := wellKnown t then return (.symbol,t)
  let (k,t) ← word (← take [.dot] t)
  match k with
  | "entries" => return (.entries,t)
  | "keys" => return (.keys,t)
  | "values" => return (.values,t)
  | _ => none

def field : Reader Field := fun t => do
  let (k,t) ← word (← take [.word "result",.dot] t)
  if k == "done" then return (.done,t)
  guard (k == "value")
  if let some t := take [.dot,.word "length"] t then return (.length,t)
  if let some t := take [.lb] t then
    let (n,t) ← count t
    return (.item n,← take [.rb] t)
  return (.value,t)

def observe : Reader Command := fun t => do
  let (f,t) ← field (← checkStart t)
  let (v,t) ← datum (← take [.comma] t)
  return (.check f v,← close t)

def next := take [.word "iterator",.dot,.word "next",.lp,.rp,.semi]

def command : Reader Command := fun t => do
  if let some t := take [.word "result",.eq] t then return (.next true,← next t)
  if let some t := next t then return (.next false,t)
  if let some t := take [.word "array",.dot,.word "push",.lp] t then
    let (d,t) ← datum t
    return (.push d,← take [.rp,.semi] t)
  observe t

def commands (cmd : Reader α) : Nat → Reader (List α)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let some (x,t) := cmd t | return ([],t)
    let (xs,t) ← commands cmd n t
    return (x::xs,t)

def isCheck : Command → Bool
  | .check .. => true
  | _ => false

def prelude (t : Tokens) : Option (List Datum × Method × Tokens) := do
  let (xs,t) ← IteratorStream.Read.list datum (← take [.word "var",.word "array",.eq] t)
  let (m,t) ← method (← take [.semi,.word "var",.word "iterator",.eq,.word "array"] t)
  return (xs,m,← take [.lp,.rp,.semi] t)

def iterate (t : Tokens) : Option Program := do
  let (xs,m,t) ← prelude t
  let (body,[]) ← commands command 48 (← take [.word "var",.word "result",.semi] t) | none
  guard (body.any isCheck)
  return .iterate xs m body

end Read
end JsProof.Test262.IteratorIndexed
