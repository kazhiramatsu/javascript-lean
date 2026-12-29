import Test262TypedWithResizeSyntax

/-!
Support a change to the current length during either conversion.
The grammar keeps the byte counts, claim type and callback argument
positions separate, and consumes the entire token stream.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedTracking (Shape Origin Transition Seen snap witness layout)
open TypedSetGate (isBig)
open TypedWith (Image Copied input)
open TypedSpan (Every every)
open TypedCallback.Read (nat increment)

namespace Read

def endpoint : Reader Nat := fun t => do
  if let some t := take [.decimal 0] t then return (0,t)
  return (1,← take [.word "byteLength"] t)

def range (t : Tokens) : Option Program := do
  let (family,t) ← helper t
  let buffer := if family = .big then "buffer" else "rab"
  let x := if family = .big then "sample" else "ta"
  let method := if family = .big then longMethod "value" else shortMethod "value"
  let (n,t) ← nat (← take (callback ++ binding "byteLength") t)
  let (mul,t) ← endpoint (← take ([.word "*"] ++ width ++ [.semi] ++ beginBuffer buffer) t)
  let t ← take (maximum ++ [.word "byteLength"] ++ endBuffer ++ view x buffer ++ method ++ resize buffer) t
  let (step,t) ← if let some t := take width t then some (1,t)
    else do pure (n,← take [.word "byteLength"] t)
  let (y,t) ← datum (← take returnFrom t)
  let (i,t) ← withValue (← take (endHook ++ raises "RangeError" ++ invoke x) t)
  let [] ← take ([.rc,.rp,.semi] ++ close) t | none
  return ⟨family,⟨mul*n,n,step,none⟩,false,i,y,none,none,.rangeError⟩

def empty (t : Tokens) : Option Program := do
  let (.numeric,t) ← helper t | none
  let ⟨.word "=>",_,false⟩::t ← take [.word "TA"] t | none
  let t ← take ([.lc] ++ beginBuffer "rab" ++ [.decimal 0] ++ maximum ++ width ++ endBuffer ++
    view "ta" "rab" ++ same ++ size "ta" ++ [.comma,.decimal 0]) t
  let (y,t) ← datum (← take (shortMethod "value" ++ resize "rab" ++ width ++ returnFrom) (← finish t))
  let (i,t) ← withValue (← take (endHook ++ binding "result" ++ invoke "ta") t)
  let t ← finish (← take (same ++ size "result" ++ [.comma,.decimal 0]) t)
  let [] ← take close (← finish (← take (same ++ [.word "rab",.dot,.word "byteLength",.comma] ++ width) t)) | none
  return ⟨.numeric,⟨0,1,1,none⟩,false,i,y,some [],none,.returned []⟩

def letVar (x : String) : Parts := [.word "let",.word x,.eq]

def extend (t : Tokens) : Option Program := do
  let (n,t) ← nat (← take (letVar "rab" ++ [.word "new",.word "ArrayBuffer",.lp]) t)
  let (m,t) ← nat (← take maximum t)
  let (xs,t) ← many 11 "ta" 0 (← take (endBuffer ++ letVar "ta" ++
    [.word "new",.word "Int8Array",.lp,.word "rab",.rp,.semi]) t)
  let (old,t) ← column "ta" t
  let (offset,t) ← datum (← take (letVar "index") t)
  let (r,t) ← nat (← take ([.semi] ++ letVar "value" ++ [.lc,.word "valueOf",.lp,.rp,.lc] ++ resize "rab") t)
  let (y,t) ← datum (← take returnFrom t)
  let t ← take (endHook ++ letVar "result" ++ invoke "ta" ++ pair "index" "value") t
  let (next,t) ← column "ta" t
  let (out,[]) ← column "result" t | none
  return ⟨.numeric,⟨n,m,r,some xs⟩,false,offset,y,some old,some next,.returned out⟩

def shrinkCall (index : Bool) (returned : Datum) : Reader (Datum × Datum) := fun t => do
  if index then
    let (x,t) ← datum (← take [.word "index",.comma] t)
    return ((returned,x),← take [.rp,.semi] t)
  let (i,t) ← withValue t
  return ((i,returned),t)

def classifier := binding "converted" ++ [.word "isFloatTypedArrayConstructor",.lp,.word "TA",.rp,
  .word "?",.word "NaN",.colon,.decimal 0,.semi]

def expect (draft : Bool) : Reader OutcomeClaim := fun t => do
  if draft then return (.typeError,← finish (← take [.rc] t))
  let (first,t) ← datum (← take (classifier ++ compare ++ [.word "result",.comma,.lb]) t)
  return (.blanks first,← finish (← take [.comma,.word "converted",.comma,.word "converted",.rb] t))

def shrink (draft : Bool) (t : Tokens) : Option Program := do
  let (family,t) ← helper t
  guard (family = if draft then .big else .numeric)
  let (n,t) ← nat (← take (callback ++ beginBuffer "buffer") t)
  let (m,t) ← nat (← take ([.word "*"] ++ width ++ maximum) t)
  let (xs,t) ← many 11 "sample" 0 (← take ([.word "*"] ++ width ++ endBuffer ++ view "sample" "buffer") t)
  let t ← take (binding "calls" ++ [.decimal 0,.semi]) t
  let index := (take (longMethod "index") t).isSome
  let t ← increment "calls" (← take (longMethod (if index then "index" else "value")) t)
  let (ret,t) ← datum (← take (resize "buffer" ++ width ++ returnFrom) t)
  let pre := if draft then raises "TypeError" else binding "result"
  let ((i,y),t) ← shrinkCall index ret (← take (endHook ++ pre ++ invoke "sample") t)
  let (want,t) ← expect draft t
  let t ← finish (← take (same ++ [.word "calls",.comma,.decimal 1]) t)
  let (after,t) ← TypedSetGate.Read.literal 11 (← take (compare ++ [.word "sample",.comma,.lb]) t)
  let [] ← take close (← finish t) | none
  return ⟨family,⟨n,m,1,some xs⟩,index,i,y,none,some after,want⟩

end Read

def parse : Profile → Tokens → Option Program
  | .resize,t => Read.range t <|> Read.empty t
  | .extend,t => Read.extend t
  | .shrink,t => Read.shrink false t
  | .draft,t => Read.shrink true t
end JsProof.Test262.TypedWithResize
