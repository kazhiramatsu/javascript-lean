import Test262IteratorStableStage
import Test262TypedRABIteratorStart

/-!
The outer helper declaration fixes one iterator kind for the entire
source. An abrupt entry may occur directly or in the argument position
of Array.from. In both positions the typed method is evaluated first.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABViews
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open IteratorResize (Buffer Image Region Name owner extent Trace iterator layout HeapState)
open IteratorRegrow (Views)
open IteratorStable (Setup Action Engine Grammar Part)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name throwing)
open TypedRABIterator.Read (direct)
open IteratorRegrow.Read (fromTokens)

abbrev Shape := Indexed.Kind
abbrev Tokens := IteratorStable.Tokens
def lexAll := IteratorStable.lexAll

inductive Expected where
  | raised (wrapped : Bool)
  | normal (xs : List Nat)
  deriving Repr, Lean.ToExpr

structure Query where
  kind : Shape
  view : Name
  expected : Expected
  deriving Repr, Lean.ToExpr

abbrev Piece := Part Shape Query

structure Script where
  kind : Shape
  body : IteratorStable.Module Shape Query
  deriving Repr, Lean.ToExpr

namespace Read

def value : List KeyedTable.Read.Atom :=
  [.word "function",.word "IteratorToNumbers",.lp,.word "iterator",.rp,.lc,
   .word "let",.word "result",.eq,.lb,.rb,.semi,.word "for",.lp,.word "let",
   .word "value",.word "of",.word "iterator",.rp,.lc,.word "result",.dot,
   .word "push",.lp,.word "Number",.lp,.word "value",.rp,.rp,.semi,.rc,
   .word "return",.word "result",.semi,.rc]

def helper : Reader Shape := fun t => do
  if let some t := take value t then return (.value,t)
  let t ← take [.word "function",.word "ValuesFromTypedArrayEntries",.lp,.word "ta",.rp,.lc,
    .word "let",.word "result",.eq,.lb,.rb,.semi,.word "let",.word "expectedKey",.eq,
    .decimal 0,.semi,.word "for",.lp,.word "let",.lb,.word "key",.comma,.word "value",
    .rb,.word "of",.word "ta",.dot,.word "entries",.lp,.rp,.rp,.lc,.word "assert",.dot,
    .word "sameValue",.lp,.word "key",.comma,.word "expectedKey",.comma] t
  let (_,t) ← text t
  return (.entry,← take [.rp,.semi,.word "++",.word "expectedKey",.semi,.word "result",.dot,
    .word "push",.lp,.word "Number",.lp,.word "value",.rp,.rp,.semi,.rc,
    .word "return",.word "result",.semi,.rc] t)

def collect : Reader (Name × Shape) := fun t => do
  if let some t := take fromTokens t then
    let ((x,.key),t) ← direct t | none
    return ((x,.key),t)
  if let some t := take [.word "IteratorToNumbers",.lp] t then
    let ((x,.value),t) ← direct t | none
    return ((x,.value),t)
  let (x,t) ← name (← take [.word "ValuesFromTypedArrayEntries",.lp] t)
  return ((x,.entry),t)

def query : Reader Query := fun t => do
  if let some t := take throwing t then
    let arg := take fromTokens t
    let ((x,k),t) ← direct (arg.getD t)
    let t ← if arg.isSome then take [.rp] t else some t
    return (⟨k,x,.raised arg.isSome⟩,← take [.semi,.rc,.rp,.semi] t)
  let ((x,k),t) ← collect (← take [.word "assert",.dot,.word "compareArray",.lp] t)
  let (xs,t) ← IteratorRegrow.Read.expect 9 (← take [.rp,.comma,.lb] t)
  return (⟨k,x,.normal xs⟩,← take [.rp,.semi] t)

end Read

def grammar : Grammar Shape Query := ⟨Read.helper,Read.query⟩
def read := grammar.read

def grouped (items : List Piece) : Option Script := do
  let (kind,tail) := match items with
    | .decl k :: rest => (k,rest)
    | _ => (Indexed.Kind.key,items)
  let body ← IteratorStable.assemble tail
  guard body.declarations.isEmpty
  return ⟨kind,body⟩

def parse (ts : Tokens) : Option Script := do grouped (← grammar.parts 512 ts)
end JsProof.Test262.TypedRABViews
