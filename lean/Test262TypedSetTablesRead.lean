import Test262TypedSetTablesSyntax

/-!
Bindings and constructor comparisons determine the source element
type. Helpers with unused factories and shared buffers still visit
their full selected constructor roster.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTables
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
namespace Read

def choose (name : String) (k : Family) : Reader Choice := fun t => do
  let t ← take (binding name ++ [.word "TA"]) t
  let ⟨.equal true false,_,_⟩::t := t | none
  if k = .big then
    return (.otherBig,← take [.word "BigInt64Array",.word "?",.word "BigUint64Array",
      .colon,.word "BigInt64Array",.semi] t)
  return (.otherFloat,← take [.word "Float32Array",.word "?",.word "Float64Array",
    .colon,.word "Float32Array",.semi] t)

def direct (k : Family) (ctor : String) : Reader Column := fun t => do
  let t ← take [.word "src",.eq,.word "new",.word ctor,.lp,.lb] t
  let (xs,t) ← TypedCallback.Read.array k 11 t
  return (xs,← take [.rp,.semi] t)

def finishBatch (r : Roster) (policy : Policy) (rows : List Batch) (t : Tokens) :
    Option Program := do
  let some [] := take (endOf r policy) t | none
  return ⟨r,policy,rows⟩

def third (r : Roster) (kind : Choice) (ctor : String) : Reader Batch := fun t => do
  let k := r.family
  let (n,t) ← buffer "sab1" ctor (← take [.word "var"] t)
  let (xs,t) ← shared k "src" ctor "sab1" n t
  let t ← take [.word "var",.word "sab2",.semi] t
  group k (.fixed .shared kind xs) (some "sab2") t

def allShared (r : Roster) (kind : Choice) (xs : Column) (t : Tokens) : Option Program := do
  let k := r.family
  let (first,t) ← group k (.fixed .shared kind xs) none t
  let (later,name) ← match kind with
    | .selected => some (Choice.selected,"TA")
    | .otherBig => some (.int64,"BigInt64Array")
    | .int32 => some (.int32,"other")
    | _ => none
  let ((how,ys),t) ←
    if later = .selected then
      (TypedSetGate.Read.create k "src" t).map fun (ys,t) => ((Supply.factory,ys),t)
    else (direct k name t).map fun (ys,t) => ((Supply.literal,ys),t)
  let (second,t) ← group k (.fixed how later ys) (some "sab") t
  let (last,t) ← third r later name t
  finishBatch r .mutable [first,second,last] t

def alternate (r : Roster) (t : Tokens) : Option Program := do
  let k := r.family
  if let some (other,t) := choose "other" k t then
    guard (r ≠ .integers)
    let (xs,t) ← direct k "other" (← take [.word "var"] t)
    let (a,t) ← group k (.fixed .literal other xs) none (← take sample t)
    return ← finishBatch r .mutable [a] t
  if r = .bigs then
    let (n,t) ← buffer "sab" "BigInt64Array" (← take [.word "var"] t)
    let (op,t) ← choose "otherCtor" .big t
    let (xs,t) ← shared k "src" "otherCtor" "sab" n (← take [.word "var"] t)
    return ← allShared r op xs (← take sample t)
  guard (r = .integers)
  let t ← take (binding "other" ++ [.word "Int32Array",.semi,.word "var"]) t
  let (n,t) ← buffer "sab" "other" t
  let (xs,t) ← shared k "src" "other" "sab" n (← take [.word "var"] t)
  allShared r .int32 xs (← take sample t)

end Read

def parse (t : Tokens) : Option Program := do
  let ((r,make),t) ← Read.helper t
  let k := r.family
  if !make then
    guard (r ≠ .ordinary)
    let (a,t) ← Read.group k .slice (some "sab") (← take (Read.prefixDecl true) t)
    return ← Read.finishBatch r (if r = .integers then .every else .direct) [a] t
  if let some t := take (Read.prefixDecl false) t then
    guard (r ≠ .integers)
    let (a,t) ← Read.group k .slice none t
    return ← Read.finishBatch r .mutable [a] t
  if let some t := take (Read.sample ++ [.word "var"]) t then
    if let some (xs,t) := TypedSetGate.Read.create k "src" t then
      guard (r ≠ .integers)
      let (a,t) ← Read.group k (.fixed .factory .selected xs) none t
      return ← Read.finishBatch r .mutable [a] t
    guard (r ≠ .ordinary)
    let (n,t) ← Read.buffer "sab" "TA" t
    let (xs,t) ← Read.shared k "src" "TA" "sab" n (← take [.word "var"] t)
    return ← Read.allShared r .selected xs t
  Read.alternate r t
end JsProof.Test262.TypedSetTables
