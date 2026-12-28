import Test262TypedRange
import Test262TypedSetStoreWrites

/-!
Dense numeric and BigInt calls through the testTypedArray helper.
Direct construction with an empty argument list is kept separate
from a factory-provided initial column.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeFill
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
open TypedSetTables (Supply Initialized view)
open TypedSetGate (layout)

open TypedRange (bounded digit supported machine)
open TypedSetStore (Edits Edit image Applied)
open TypedColumn (lane normalize)
open DataViews (History Admits replay)

abbrev Tokens := Lex.Tokens
def lexAll := TypedRange.lexAll

structure Row where
  how : Supply
  input : Column
  value : V
  first : V
  last : V
  expected : Column
  deriving Repr, Lean.ToExpr

def Row.request (r : Row) := Request.fill r.value r.first r.last

structure Program where
  family : Family
  rows : List Row
  deriving Repr, Lean.ToExpr

namespace Read

def extra : Reader V := fun t => do
  if let some t := take [.comma] t then TypedRange.Read.primitive t else return (.undef,t)

def receiver : Reader (Supply × Column) := fun t => do
  if let some t := take [.word "new",.word "TA",.lp,.rp] t then
    return ((.literal,[]),t)
  let (xs,t) ← TypedRange.Read.constructor t
  return ((.factory,xs),t)

def row : Reader Row := fun t => do
  let ((how,xs),t) ← receiver (← take TypedRange.Read.compare t)
  let (x,t) ← TypedRange.Read.primitive (← take [.dot,.word "fill",.lp] t)
  let (a,t) ← extra t
  let (b,t) ← extra t
  let (ys,t) ← TypedRange.Read.results (← take [.rp] t)
  return (⟨how,xs,x,a,b,ys⟩,t)

def rows : Nat → Tokens → Option (List Row)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take TypedSetGate.Read.endOf t then return []
    let (entry,t) ← row t
    return entry :: (← rows n t)

end Read

def parse (t : Tokens) : Option Program := do
  let (f,t) ← TypedCallback.Read.family t
  return ⟨f,← Read.rows 17 t⟩
end JsProof.Test262.TypedRangeFill
