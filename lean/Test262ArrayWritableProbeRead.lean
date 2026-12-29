import Test262ArrayWritableProbeRun

/-!
The forward reference in both callbacks denotes the same array
binding, initialized before either is invoked. The setter parameter
cannot shadow it. The backing field is one ordinary identifier and
the verified auxiliary key is the same property. All helper roots
remain unshadowed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ArrayWritableProbe
open Objects Values
open Assignments (ascii)
open EnumerateOwnFlag (localName)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ProtoRealm.Read (word take)
open ArrayPrototypeIndex (startTry nextArray finish)
open ArrayHiddenIndex (indexText flag)
open ArrayLengthRestore (natural)

abbrev lexAll := ProtoRealm.lexAll

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← localName ts
  guard (x != "verifyEqualTo" && x != "verifyWritable" && x != "verifyProperty" &&
    x != "arguments" && x != "eval")
  return (x,t)

def callbacks (ts : Tokens) :
    Option (String × String × String × String × Tokens) := do
  let (g,t) ← binding (← take [.word "function"] ts)
  let t ← take [.lp,.rp,.lc,.word "return"] t
  let ⟨.word _,false⟩::_ := t | none
  let (x,t) ← binding t
  let (field,t) ← word (← take [.dot] t)
  guard (field != "__proto__" && field != "length")
  let (s,t) ← binding (← take [.semi,.rc,.word "function"] t)
  let (arg,t) ← localName (← take [.lp] t)
  guard (x != g && x != s && s != g && arg != x)
  let t ← take [.rp,.lc,.word x,.dot,.word field,.eq,.word arg,.semi,.rc] t
  return (g,s,x,field,t)

def parse (ts : Tokens) : Option Program := do
  let (g,s,x,field,t) ← callbacks ts
  let (i,t) ← indexText (← startTry t)
  let t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,.word "return"] t
  let ⟨.number _,false⟩::_ := t | none
  let (v,t) ← natural t
  let (y,t) ← nextArray (← take [.semi,.rc,.comma,.word "configurable",.colon,.word "true"] t)
  guard (x == y)
  let k := Lexeme.str ((Nat.toDigits 10 i).map Char.toNat)
  let (n,t) ← natural (← take [k,.comma,.lc,.word "get",.colon,.word g,.comma,
    .word "set",.colon,.word s,.comma,.word "configurable",.colon,.word "false",.rc,.rp,
    .semi,.word x,.lb,.number i,.rb,.eq] t)
  let t ← take [.semi,.word "verifyEqualTo",.lp,.word x,.comma,k,.comma,.word g,.lp,.rp,.rp,
    .semi,.word "verifyWritable",.lp,.word x,.comma,k,.comma,.str (ascii field),.rp,.semi] t
  let (e,t) ← flag (← take [.word "verifyProperty",.lp,.word x,.comma,k,.comma,.lc,
    .word "enumerable",.colon] t)
  let (c,t) ← flag (← take [.comma,.word "configurable",.colon] t)
  let t := match t with
    | ⟨.comma,_⟩::t => t
    | t => t
  let [] ← finish i (← take [.rc,.rp,.semi] t) | none
  return ⟨i,v,ascii field,n,e,c⟩

end JsProof.Test262.ArrayWritableProbe
