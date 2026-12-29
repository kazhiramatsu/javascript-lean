import Test262DateInstantConstructorRun
import Test262DateAppearanceRead

/-! Require the same date binding and the exact method in both accesses.
Only literal assertion messages and an empty new argument list are allowed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DateInstantConstructor
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take)
open EnumerateOwnFlag (localName endAssert)
open ArrayLengthRestore (natural same)
open DateInstantProperty (method)

abbrev lexAll := DateAppearance.lexAll

def parse (ts : Tokens) : Option Program := do
  let ⟨.word expected,_⟩::t ← take [.word "isConstructor",.lp,.word "Date",.dot,
    .word "prototype",.dot,.word method.key,.rp,.comma] (← same ts) | none
  guard (expected == "true" || expected == "false")
  let (x,t) ← localName (← take [.word "var"] (← endAssert t))
  guard (x != "isConstructor" && x != "Date" && x != "TypeError" && x != "RangeError")
  let (n,t) ← natural (← take [.eq,.word "new",.word "Date",.lp] t)
  let ⟨.word error,_⟩::t ← take [.rp,.semi,.word "assert",.dot,.word "throws",.lp] t | none
  guard (error == "TypeError" || error == "RangeError")
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word "new",.word x,.dot,
    .word method.key,.lp,.rp,.semi,.rc] t
  let [] ← endAssert t | none
  return ⟨expected == "true",n,error == "TypeError"⟩

end JsProof.Test262.DateInstantConstructor
