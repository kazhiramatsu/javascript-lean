import Test262TypedSetEffectsSyntax

/-!
Read each successful observation or the expected exception followed
by the complete target assertion. The two harness combinations are
parsed separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)


open TypedSetGate (isBig)
open TypedSetGate.Id (first obj thrower valueOf)
open TypedSetStore (Edit Edits image)
open TypedSetGate.Read (create literal endOf)
namespace Read

def checked (name : String) : Reader Column := fun t => do
  let t ← take [.word "assert",.lp,.word "compareArray",.lp,.word name,.comma,.lb] t
  let (xs,t) ← literal 16 t
  return (xs,← finish (← take [.rp] t))

def set : Reader V := fun t => do
  let t ← take [.word "sample",.dot,.word "set",.lp,.word "obj"] t
  if let some t := take [.comma] t then
    let (d,t) ← datum t
    return (.primitive d,← take [.rp,.semi] t)
  return (.undef,← take [.rp,.semi] t)

def abrupt (k : Family) (t : Tokens) : Option Program := do
  let ((n,xs),t) ← header t
  let (getters,t) ← handlers false xs 11 t
  let (sample,t) ← create k "sample" (← take [.word "var"] t)
  let (ty,t) ← match take (raises "TypeError") t with
    | some t => some (true,t)
    | none => (take (raises "Test262Error") t).map (false,·)
  let (offset,t) ← set t
  let t ← finish (← take [.rc] t)
  let (after,t) ← checked "sample" t
  let some [] := take endOf t | none
  return ⟨k,sample,⟨n,xs,getters⟩,offset,.raised ty after⟩

def log := take (binding "calls" ++ [.lb,.rb,.semi])

def ordinary (k : Family) (sample : Column) (t : Tokens) : Option Program := do
  let setup := log t
  let ((n,xs),t) ← header (setup.getD t)
  let (getters,t) ← handlers setup.isSome xs 11 t
  let (offset,t) ← set t
  let (after,t) ← checked "sample" t
  let (expect,t) ← match setup with
    | some _ => (checked "calls" t).map fun (events,t) => (Expect.order after events,t)
    | none => some (.cells after,t)
  let some [] := take endOf t | none
  return ⟨k,sample,⟨n,xs,getters⟩,offset,expect⟩

def zero (field : String) : Reader Nat := fun t => do
  let (n,t) ← nat (← take same t)
  return (n,← finish (← take [.comma,.word "sample",.dot,.word field] t))

def later (k : Family) (sample : Column) (t : Tokens) : Option Program := do
  let ((n,xs),t) ← header t
  let (i,t) ← getter t
  let t ← done (← take cut t)
  let t ← take [.word "let",.word "get2Called",.eq,.word "false",.semi] t
  let (j,t) ← getter t
  guard (i ≠ j)
  guard (!xs.any fun x => decide (x.1 = i ∨ x.1 = j))
  let t ← take [.word "get2Called",.eq,.word "true",.semi] t
  let (v,t) ← result t
  let (offset,t) ← set (← done t)
  let (.flag seen,t) ← datum (← take same t) | none
  let t ← finish (← take [.comma,.word "get2Called"] t)
  let (bytes,t) ← zero "byteLength" t
  let (off,t) ← zero "byteOffset" t
  let (size,t) ← zero "length" t
  let some [] := take endOf t | none
  return ⟨k,sample,⟨n,xs,[(i,.cut),(j,.mark v)]⟩,offset,.later seen bytes off size⟩

end Read

def parse (t : Tokens) : Option Program := do
  let (k,t) ← TypedCallback.Read.family t
  if let some t := take [.word "var"] t then
    if let some (xs,t) := create k "sample" t then return ← Read.ordinary k xs t
  Read.abrupt k t

def parseLate (t : Tokens) : Option Program := do
  let (k,t) ← TypedCallback.Read.family t
  let (xs,t) ← create k "sample" (← take [.word "var"] t)
  Read.later k xs t
end JsProof.Test262.TypedSetEffects
