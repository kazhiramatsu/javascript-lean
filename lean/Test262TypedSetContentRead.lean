import Test262TypedSetTablesReady

/-!
Two nested helper loops. The outer helper owns a single live source.
The inner callback creates a new destination per visit, using either
its own makeCtorArg or a direct count.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetContent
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
open TypedSetTables (Initialized transferred Transferred)
open TypedArrays.Transfer (offset_normal target_live typed_source mismatch)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Mode where
  | between | toBig | fromBig
  deriving Repr, Lean.ToExpr, DecidableEq

def Mode.source : Mode → Family
  | .toBig => .numeric
  | _ => .big

def Mode.target : Mode → Family
  | .fromBig => .numeric
  | _ => .big

def Mode.factory : Mode → Factory → Factory
  | .toBig,f => f
  | _,_ => .passthrough

structure Program where
  mode : Mode
  value : Datum
  deriving Repr, Lean.ToExpr

namespace Read

def helper (big : Bool) (id : String) : Parts :=
  let name := if big then "testWithBigIntTypedArrayConstructors" else "testWithTypedArrayConstructors"
  [.word name,.lp,.word "function",.lp,.word id,.comma,.word "makeCtorArg",.rp,.lc]

def init (name ctor : String) : Parts :=
  [.word name,.eq,.word "new",.word ctor,.lp,.word "makeCtorArg",.lp,.lb]

def typed (dst src : String) : Parts :=
  [.word dst,.dot,.word "set",.lp,.word src,.rp,.semi]

def closeOuter : Parts := [.rc,.rp,.semi] ++ TypedSetGate.Read.endOf

def between (t : Tokens) : Option Program := do
  let (v,t) ← datum (← take (binding "testValue") t)
  let .big _ := v | none
  let t ← take ([.semi] ++ helper true "BTA1" ++ init "srcTypedArray" "BTA1" ++
    [.word "testValue",.rb,.rp,.rp,.semi] ++ helper true "BTA2" ++
    [.word "targetTypedArray",.eq,.word "new",.word "BTA2",.lp,.decimal 1,.rp,.semi] ++
    typed "targetTypedArray" "srcTypedArray") t
  let t ← take (same ++ [.word "targetTypedArray",.lb,.decimal 0,.rb,.comma,.word "testValue"]) t
  let t ← ((take [.comma] t).bind fun t => (text t).map Prod.snd) <|> some t
  let t ← take [.rp] t
  let some [] := take closeOuter ((take [.semi] t).getD t) | none
  return ⟨.between,v⟩

def mixed (fromBig : Bool) (t : Tokens) : Option Program := do
  let src := if fromBig then "bigTypedArray" else "littleTypedArray"
  let dst := if fromBig then "littleTypedArray" else "bigTypedArray"
  let sourceCtor := if fromBig then "BTA" else "TA"
  let destCtor := if fromBig then "TA" else "BTA"
  let (x,t) ← datum (← take (helper fromBig sourceCtor ++ init src sourceCtor) t)
  let k := if fromBig then Family.big else Family.numeric
  let x ← TypedCallback.Read.cell k x
  let count : Parts := if fromBig then [.decimal 1] else [.word "makeCtorArg",.lp,.decimal 1,.rp]
  let t ← take ([.rb,.rp,.rp,.semi] ++ helper (!fromBig) destCtor ++
    [.word dst,.eq,.word "new",.word destCtor,.lp] ++ count ++ [.rp,.semi] ++
    raises "TypeError" ++ typed dst src ++ [.rc]) t
  let some [] := take closeOuter (← finish t) | none
  return ⟨if fromBig then .fromBig else .toBig,x⟩

end Read

def parse (t : Tokens) : Option Program := do
  if let some t := take [.word "var",.word "srcTypedArray",.semi,
      .word "var",.word "targetTypedArray",.semi] t then
    return ← Read.between t
  let t ← take [.word "var",.word "bigTypedArray",.semi,
    .word "var",.word "littleTypedArray",.semi] t
  Read.mixed false t <|> Read.mixed true t
end JsProof.Test262.TypedSetContent
