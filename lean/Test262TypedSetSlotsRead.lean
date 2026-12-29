import Test262TypedSetSlotsGetter

/-!
Evaluate source roles separately. A factory filter is semantically
relevant here. Buffer helpers can themselves read a typed array length.
For shadows of length accept only the passthrough factory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlots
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
open TypedSetTables (recode writeOne active)
open TypedSetStore (State Hooks Edits Concrete Representative)
open TypedArrays.Transfer (raw_step)
open TypedArrayFamily (parentNode holderNode)
open Properties (Applied Fields)
open TypedCallbackLength (ownBase)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  k : Family
  answer : Nat
  byte : Bool
  typed : Bool
  onSource : Bool
  values : Column
  total : Nat
  mutable : Bool
  deriving Repr, Lean.ToExpr

namespace Read

def define (o : Parts) (byte : Bool) : Parts :=
  [.word "Object",.dot,.word "defineProperty",.lp] ++ o ++
  [.comma,.str (ascii (field byte)),.comma,.word "desc",.rp,.semi]

def prototype (o : String) : Parts := [.word o,.dot,.word "prototype"]
def call (s : String) : Parts :=
  [.word "sample",.dot,.word "set",.lp,.word s,.rp,.semi]

def preamble : Reader (Nat × Bool) := fun t => do
  let t ← take (binding "getCalls" ++ [.decimal 0,.semi] ++ binding "desc" ++
    [.lc,.word "get",.colon,.word "function"]) t
  let t ← take [.lp,.rp,.lc] ((take [.word "getLen"] t).getD t)
  let t ← increment "getCalls" t
  let ⟨.decimal n,_,false⟩::t ← take [.word "return"] t | none
  guard (n ≤ 65536)
  let t ← take [.semi,.rc,.rc,.semi] t
  if let some u := take (define (prototype "TypedArray") true) t then return ((n,true),u)
  return ((n,false),← take (define (prototype "TypedArray") false) t)

def other (k : Family) (xs : Column) (t : Tokens) : Option Tokens := do
  let bigs := decide (k = .big)
  let alt := if bigs then "other" else "differentTA"
  let x := if bigs then "BigInt64Array" else "Uint8Array"
  let y := if bigs then "BigUint64Array" else "Int8Array"
  let t ← take (binding alt ++ [.word "TA"]) t
  let ⟨.equal true false,_,_⟩::t := t | none
  let t ← take ([.word x,.word "?",.word y,.colon,.word x,.semi] ++
    binding "src2" ++ [.word "new",.word alt,.lp]) t
  let t ← take (if bigs then [.lb] else [.word "makeCtorArg",.lp,.lb]) t
  let (ys,t) ← TypedCallback.Read.array k 3 t
  guard (xs = ys)
  let t ← take (if bigs then [.rp,.semi] else [.rp,.rp,.semi]) t
  take (binding "src3" ++ [.word "new",.word alt,.lp,.word "sample",.dot,.word "buffer",
    .comma,.decimal 0,.comma,.decimal 2,.rp,.semi]) t

def views (k : Family) (byte : Bool) : Reader (Bool × Bool × Column) := fun t => do
  let t ← take (binding "sample" ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",
    .lp,.decimal 2,.rp,.rp,.semi]) t
  let install := define (prototype "TA") byte
  let dst := define [.word "sample"] byte
  if let some t := take (install ++ dst ++ [.word "sample",.dot,.word "set",.lp,.lb]) t then
    guard (!byte)
    let (xs,t) ← TypedCallback.Read.array k 3 t
    return ((false,false,xs),← take [.rp,.semi] t)
  let (xs,t) ← TypedCallback.Read.named k "src" t
  let rest := if byte then other k xs t else some t
  let t ← take install (← rest)
  let extra := if byte then define [.word "src2"] byte ++ define [.word "src3"] byte else []
  let own := take (define [.word "src"] byte ++ extra) t
  let t ← own <|> take dst t
  let calls := call "src" ++ (if byte then call "src2" ++ call "src3" else [])
  return ((true,own.isSome,xs),← take calls t)

end Read

def parse (t : Tokens) : Option Program := do
  let ((answer,byte),t) ← Read.preamble t
  let (k,t) ← TypedCallback.Read.family t
  let ((typed,onSource,xs),t) ← Read.views k byte t
  let (total,t) ← nat (← take (same ++ [.word "getCalls",.comma]) t)
  let t ← finish t
  let mutable := decide (k = .big) && byte && !onSource
  let last := if mutable then TypedSetGate.Read.endOf else ([.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi] : Parts)
  let some [] := take last t | none
  return ⟨k,answer,byte,typed,onSource,xs,total,mutable⟩
end JsProof.Test262.TypedSetSlots
