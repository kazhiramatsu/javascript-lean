import Test262ArgumentBagTagRun

/-!
The getter closes over the result binding and uses its receiver.
A return line terminator, an extra callback action, or rebinding of
the function or assertion roots falls outside this grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ArgumentBagTag
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take)
open EnumerateOwnFlag (localName text endAssert)
open Assignments (ascii)

abbrev lexAll := ProtoRealm.lexAll

def binding (ts : Tokens) := do
  let (x,t) ← localName (← take [.word "var"] ts)
  guard (x != "arguments" && x != "eval")
  return (x,← take [.eq] t)

def parse (ts : Tokens) : Option Program := do
  let (obj,t) ← binding ts
  let (flag,t) ← binding (← take [.lc,.rc,.semi] t)
  let (fn,t) ← binding (← take [.word "false",.semi] t)
  let ⟨.word "arguments",false⟩::t ← take [.word "function",.lp,.rp,.lc,.word "return"] t | none
  let (bag,t) ← binding (← take [.semi,.rc,.semi] t)
  guard (obj != flag && obj != fn && flag != fn && obj != bag && flag != bag && fn != bag)
  let (k,t) ← text (← take [.word "new",.word fn,.lp,.rp,.semi,.word "Object",.dot,
    .word "defineProperty",.lp,.word bag,.comma] t)
  guard (DescriptorScripts.ordinaryName k && k != ascii "callee" && k != ascii "length")
  let (tag,t) ← text (← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,
    .word flag,.eq,.lp] t)
  let ⟨.lc,false⟩::t ← take [.same,.word "Object",.dot,.word "prototype",.dot,
    .word "toString",.dot,.word "call",.lp,.word "this",.rp,.rp,.semi,.word "return"] t | none
  let t ← take [.rc,.semi,.rc,.comma,.word "enumerable",.colon,.word "true",.rc,.rp,.semi,
    .word "Object",.dot,.word "defineProperties",.lp,.word obj,.comma,.word bag,.rp,.semi,
    .word "assert",.lp,.word flag] t
  let [] ← endAssert t | none
  return ⟨k,tag⟩

end JsProof.Test262.ArgumentBagTag
