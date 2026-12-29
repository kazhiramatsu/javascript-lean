import Test262TypedFilterCutResult
import Test262TypedAnswerRead

/-!
Whole Script reader for first-call detachment or a fixed/tracking resize. The inspected size, first value, count and result assertion stay explicit in the syntax tree.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open TypedWith (Image fetches)
open TypedSpecies (resultId)
open TypedTransform.Projection (Creates creates)

abbrev Tokens := Lex.Tokens
def lexAll := TypedAnswer.lexAll

inductive Expect where
  | first (head : Datum)
  | numeric (head floating integer : Datum)
  | fail
  deriving Repr, Lean.ToExpr

structure Program where
  c : Case
  n : Nat
  seed : Column
  initial : Datum
  expectedCount : Nat
  result : Expect
  deriving Repr, Lean.ToExpr

def Expect.output (e : Element) : Expect → Option Column
  | .first d => some [d]
  | .numeric d pos neg => some [d,if floating e then pos else neg]
  | .fail => none

namespace Read
open TypedCallback.Read (nat increment)
open TypedAnswer.Read (ctor endAll ret sample)

def size : Parts := [.word "TA",.dot,.word "BYTES_PER_ELEMENT"]
def detach : Parts := [.word "$DETACHBUFFER",.lp,.word "sample",.dot,.word "buffer",.rp,.semi]
def resize : Parts := [.word "buffer",.dot,.word "resize",.lp] ++ size ++ [.rp,.semi]
def count (x : String) : Reader Nat := fun t => do
  let (n,t) ← nat (← take (same ++ [.word x,.comma]) t)
  return (n,← finish t)

def prefixCall : Parts := [.word "sample",.dot,.word "filter",.lp,.word "function",.lp,
  .word "value",.comma,.word "index"]

def change (action : Parts) (counter : String) : Reader Datum := fun t => do
  let ⟨.equal true false,_,_⟩::t ← take [.word "if",.lp,.word counter] t | none
  let (v,t) ← datum (← take ([.decimal 0,.rp,.lc] ++ same ++ [.word "value",.comma]) t)
  let t ← take (action ++ [.rc,.word "else",.lc] ++ same ++
    [.word "value",.comma,.word "undefined",.comma]) (← finish t)
  let (_,t) ← text t
  return (v,← take [.plus,.word "index",.rp,.semi] t)

def compare : Parts := [.word "assert",.dot,.word "compareArray",.lp,.word "result",.comma,.lb]

def result (big : Bool) : Reader Expect := fun t => do
  if big then
    let (d,t) ← datum (← take compare t)
    return (.first d,← take [.rb,.rp,.semi] t)
  let t ← take (binding "converted" ++ [.word "isFloatTypedArrayConstructor",.lp,.word "TA",
    .rp,.word "?"]) t
  let (yes,t) ← datum t
  let (no,t) ← datum (← take [.colon] t)
  let (d,t) ← datum (← take ([.semi] ++ compare) t)
  return (.numeric d yes no,← take [.comma,.word "converted",.rb,.rp,.semi] t)

def normal (big : Bool) : Reader Program := fun t => do
  let t ← take (binding "loops" ++ [.decimal 0,.semi]) t
  let (.count n,t) ← sample "sample" t | none
  let t ← take (binding "result" ++ prefixCall ++ [.rp,.lc]) t
  let t ← if big then take (binding "flag" ++ [.word "true",.semi]) t else some t
  let (v,t) ← change detach "loops" t
  let t ← if big then take [.word "flag",.eq,.word "false",.semi] t else some t
  let t ← ret (← increment "loops" (← take [.rc] t))
  let t ← take ([.word (if big then "flag" else "true"),.semi] ++ endAll) t
  let (calls,t) ← count "loops" t
  let (goal,t) ← result big t
  return (⟨if big then .first else .number,n,[],v,calls,goal⟩,t)

def abrupt (shrink : Bool) (xs : Column) : Reader Program := fun t => do
  let t ← take (binding "calls" ++ [.decimal 0,.semi] ++ raises "TypeError" ++ prefixCall ++
    [.comma,.word "array",.rp,.lc]) t
  let t ← finish (← take (same ++ [.word "index",.comma,.word "calls"]) t)
  let t ← finish (← take (same ++ [.word "array",.comma,.word "sample"]) t)
  let (v,t) ← change (if shrink then resize else detach) "calls" t
  let t ← ret (← increment "calls" (← take [.rc] t))
  let t ← take ([.word "true",.semi] ++ endAll ++ endAll) t
  let (calls,t) ← count "calls" t
  return (⟨if shrink then .shrink else .detach,xs.length,xs,v,calls,.fail⟩,t)

def excluding (ts : Tokens) : Option Program := do
  let (f,t) ← family ts
  let (p,t) ← if let some (.list xs,tail) := sample "sample" t then
      do guard (f = .big); abrupt false xs tail
    else normal (decide (f = .big)) t
  let [] ← take [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,.str (ascii "immutable"),
    .rb,.rp,.semi] t | none
  return p

def preamble : Parts := [.word "testWithBigIntTypedArrayConstructors",.lp,.word "function",
  .lp,.word "TA",.rp,.lc,.lb,.word "false",.comma,.word "true",.rb,.dot,.word "forEach",
  .lp,.word "function",.lp,.word "fixedLength",.rp,.lc] ++ binding "buffer" ++
  [.word "new",.word "ArrayBuffer",.lp,.decimal 3,.word "*"] ++ size ++
  [.comma,.lc,.word "maxByteLength",.colon,.decimal 3,.word "*"] ++ size ++
  [.rc,.rp,.semi] ++ binding "sample" ++ [.word "fixedLength",.word "?",.word "new",.word "TA",
  .lp,.word "buffer",.comma,.decimal 0,.comma,.decimal 3,.rp,.colon,.word "new",.word "TA",
  .lp,.word "buffer",.rp,.semi]

def init (i : Nat) : Reader Datum := fun t => do
  let (x,t) ← datum (← take [.word "sample",.lb,.decimal i,.rb,.eq] t)
  let .big _ := x | none
  return (x,← take [.semi] t)

def shrink (ts : Tokens) : Option Program := do
  let (x,t) ← init 0 (← take preamble ts)
  let (y,t) ← init 1 t
  let (z,t) ← init 2 t
  let (p,t) ← abrupt true [x,y,z] t
  let [] ← take (endAll ++ [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),
    .rb,.rp,.semi]) t | none
  return p

end Read

def parse (area : Area) (ts : Tokens) : Option Program := do
  let p ← if area = .draftShrink then Read.shrink ts else Read.excluding ts
  guard (p.c.area = area)
  return p
end JsProof.Test262.TypedFilterCut
