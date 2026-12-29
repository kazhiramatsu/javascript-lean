import Test262TypedRangeDetachShape
import Test262TypedRangeFillWrites
import Test262TypedCallbackLengthRead

/-!
One invocation may have an observed result binding, a poisoned
length descriptor at three sites or a postfix increment in a fresh
valueOf closure. The reader keeps those sites distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeReturn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedArraySetup (tracks plan perform maximum selected_mutable Detached)
open TypedArrays (Capacity validate)

open TypedCallbackLength (Shadow Installation installation)
open TypedColumn (Writes Normalized)
open TypedRange (bounded)
open TypedRangeDetach (Prepared ready active)
open DataViews (History Admits replay)

abbrev Tokens := Lex.Tokens
def lexAll := TypedRange.lexAll

inductive Source where
  | direct
  | count (n : Nat)
  | array (items : Column)
  deriving Repr, Lean.ToExpr

inductive Observation where
  | sameObject
  | incremented (before after : Datum) (first second : Datum)
  deriving Repr, Lean.ToExpr

structure Row where
  data : Source
  request : Request
  expect : Observation
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  hidden : Bool
  rows : List Row
  deriving Repr, Lean.ToExpr

def holder := 1
def incrementer := 2

namespace Read
open TypedCallbackLength.Read (poison proto fixedFactory)

def create (allow : Bool) : Reader Source := fun t => do
  if let some t := take [.word "new",.word "TA",.lp,.rp] t then return (.direct,t)
  guard allow
  if let some (xs,t) := TypedRange.Read.constructor t then return (.array xs,t)
  let (n,t) ← TypedCallback.Read.nat
    (← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp] t)
  return (.count n,← take [.rp,.rp] t)

def call (name : String) : Reader Request := fun t => do
  let (method,t) ← word (← take [.word name,.dot] t)
  let t ← take [.lp] t
  match method with
  | "copyWithin" => TypedRange.Read.copy t
  | "fill" =>
    let (x,t) ← TypedRange.Read.primitive t
    let (a,t) ← TypedRangeFill.Read.extra t
    let (b,t) ← TypedRangeFill.Read.extra t
    return (.fill x a b,← take [.rp] t)
  | _ => none

def pair (id result : String) : Reader Row := fun t => do
  let (sample,t) ← create true (← take (binding id) t)
  let (q,t) ← call id (← take ([.semi] ++ binding result) t)
  let t ← take ([.semi] ++ same ++ [.word result,.comma,.word id]) t
  return (⟨sample,q,.sameObject⟩,← finish t)

def getter : Reader (Family × Bool) := fun t => do
  if let some (k,t) := TypedCallback.Read.family t then return ((k,true),t)
  let (name,t) ← word t
  let f ← match name with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some Family.big
    | _ => none
  return ((f,false),← take [.lp,.word "function",.lp,.word "TA",.rp,.lc] t)

def shadowed (t : Tokens) : Option Program := do
  let ((k,allow),t) ← getter (← take (poison (proto "TypedArray") false) t)
  let (sample,t) ← create allow (← take (poison (proto "TA") false ++ binding "sample") t)
  let t ← take ([.semi] ++ poison [.word "sample"] false ++ same) t
  let (q,t) ← call "sample" t
  let t ← finish (← take [.comma,.word "sample"] t)
  let [] ← take fixedFactory t | none
  return ⟨k,true,[⟨sample,q,.sameObject⟩]⟩

def observed (what : Parts) : Reader Datum := fun t => do
  let (x,t) ← datum (← take (same ++ what ++ [.comma]) t)
  return (x,← finish t)

def counted (t : Tokens) : Option (List Row) := do
  let (sample,t) ← create true (← take (binding "sample") t)
  let (initial,t) ← datum (← take ([.semi] ++ binding "n") t)
  let t ← take [.semi,.word "sample",.dot,.word "fill",.lp,.lc,.word "valueOf",.lp,.rp,
    .lc,.word "return"] t
  let t ← increment "n" t
  let t ← take [.rc,.rc,.rp,.semi] t
  let (final,t) ← observed [.word "n"] t
  let (x,t) ← observed [.word "sample",.lb,.decimal 0,.rb] t
  let (y,t) ← observed [.word "sample",.lb,.decimal 1,.rb] t
  let [] ← take TypedSetGate.Read.endOf t | none
  return [⟨sample,.fill (.object holder) .undef .undef,.incremented initial final x y⟩]

def paired (t : Tokens) : Option (List Row) := do
  let (a,t) ← pair "sample1" "result1" t
  let (b,t) ← pair "sample2" "result2" t
  let [] ← take TypedSetGate.Read.endOf t | none
  return [a,b]

end Read

def parse (t : Tokens) : Option Program := do
  if let some p := Read.shadowed t then return p
  let (k,t) ← TypedCallback.Read.family t
  return ⟨k,false,← (Read.counted t <|> Read.paired t)⟩
end JsProof.Test262.TypedRangeReturn
