import Test262GlobalLockedShadowRun

/-!
The declared global and both property names coincide. Reserved
intrinsic, harness and Object.prototype names are excluded. A string
thrown by the failed guard is not evaluated on the successful path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GlobalLockedShadow
open JsProof.Test262.Runtime (Tokens)
open Assignments (ascii)
open ProtoRealm.Read (take)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (natural same)

abbrev lexAll := ProtoRealm.lexAll

def test (x : String) (ts : Tokens) := do
  natural (← take [.word "this",.dot,.word "hasOwnProperty",.lp,.str (ascii x),.rp,
    .both,.word x,.same] ts)

def expected (x : String) (ts : Tokens) : Option Nat := do
  if let some t := take [.word "if",.lp,.bang,.lp] ts then
    let (n,t) ← test x t
    let [⟨.str _,false⟩,⟨.semi,_⟩,⟨.rc,_⟩] ← take [.rp,.rp,.lc,.word "throw"] t | none
    return n
  let (n,t) ← test x (← same ts)
  let [] ← endAssert (← take [.comma,.word "true"] t) | none
  return n

def parse (ts : Tokens) : Option Program := do
  let (k,t) ← text (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "Object",.dot,.word "prototype",.comma] ts)
  let (v,t) ← natural (← take [.comma,.lc,.word "value",.colon] t)
  let (x,t) ← localName (← take [.comma,.word "writable",.colon,.word "false",.comma,
    .word "enumerable",.colon,.word "false",.comma,.word "configurable",.colon,
    .word "false",.rc,.rp,.semi,.word "var"] t)
  guard (k == ascii x && DescriptorScripts.ordinaryName k)
  let (a,t) ← natural (← take [.eq] t)
  let e ← expected x (← take [.semi] t)
  return ⟨x,v,a,e⟩

end JsProof.Test262.GlobalLockedShadow
