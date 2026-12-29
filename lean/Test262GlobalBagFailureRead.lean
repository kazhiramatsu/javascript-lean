import Test262GlobalBagFailureRun

/-! A fresh Script global with three distinct declared vars. The
added property is a fresh non-index string, outside all descriptor
fields. The catch parameter cannot hide the result or error roots. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.GlobalBagFailure
open JsProof.Test262.Runtime (Tokens)
open EnumerateOwnFlag (localName text endAssert)
open ProtoRealm.Read (take)
open Assignments (ascii)
open Values

abbrev lexAll := ProtoRealm.lexAll

def regular (s : Text) :=
  DescriptorScripts.ordinaryName s &&
  !(["get","set","writable","configurable","enumerable","value"] : List String).any
    (fun n => ascii n == s)

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← localName (← take [.word "var"] ts)
  guard (regular (ascii x))
  return (x,← take [.eq] t)

def handler (result : String) (t : Tokens) : Option Tokens := do
  let (e,t) ← localName (← take [.rc,.word "catch",.lp] t)
  guard (e != result && e != "TypeError" && e != "Test262Error")
  let ⟨.word "new",false⟩::t ← take [.rp,.lc,.word "if",.lp,.bang,.lp,
    .word e,.word "instanceof",.word "TypeError",.rp,.rp,.lc,.word "throw"] t | none
  let (_,t) ← text (← take [.word "Test262Error",.lp] t)
  take [.plus,.word e,.rp,.semi,.rc,.word result,.eq,.word "true",.semi,.rc] t

def parse (ts : Tokens) : Option Program := do
  let (g,t) ← binding ts
  let (a,t) ← binding (← take [.word "this",.semi] t)
  let (b,t) ← binding (← take [.lc,.rc,.semi] t)
  guard (a != b && g != a && g != b)
  let (k,t) ← text (← take [.word "false",.semi,.word "try",.lc,.word "Object",.dot,
    .word "defineProperty",.lp,.word "this",.comma] t)
  guard (regular k && k != ascii g && k != ascii a && k != ascii b)
  let ⟨.lc,false⟩::t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,
    .word b,.eq,.lp,.word "this",.same,.word g,.rp,.semi,.word "return"] t | none
  let t ← take [.rc,.semi,.rc,.comma,.word "enumerable",.colon,.word "true",.comma,
    .word "configurable",.colon,.word "true",.rc,.rp,.semi,.word "Object",.dot,
    .word "defineProperties",.lp,.word a,.comma,.word "this",.rp,.semi] t
  let (f,t) ← localName (← take [.word "finally",.lc,.word "delete",.word "this",.dot]
    (← handler b t))
  guard (k == ascii f)
  let t ← take [.semi,.rc,.word "assert",.lp] t
  let (yes,t) := match t with
    | ⟨.bang,_⟩::t => (false,t)
    | t => (true,t)
  let [] ← endAssert (← take [.word b] t) | none
  return ⟨g,a,b,k,yes⟩

end JsProof.Test262.GlobalBagFailure
