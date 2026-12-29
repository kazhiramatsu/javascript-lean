import Test262EnumerateTrapMapRun

/-! The same restricted target and trap grammar as the ordinary
enumeration traces, with no outer get override. The log assertion
checks the outer calls in order. Lookup checks still run inside. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerateTrapMap
open EnumerateTraps.Read (unique text target outerOwn outerKeys checker)
open ProtoRealm.Read (take)
open ProxyCall.Read (init assertionEnd)

abbrev lexAll := EnumerateTraps.lexAll

def parse (ts : Runtime.Tokens) : Option Program := do
  let (log,t) ← init ts
  let (start,t) ← text t
  let (obj,t) ← init (← take [.semi] t)
  let (input,t) ← target t
  let (handler,t) ← init (← take [.semi] t)
  let (own,t) ← outerOwn log obj (← take [.word "allowProxyTraps",.lp,.lc] t)
  let (keys,t) ← outerKeys log obj t
  let (check,t) ← init t
  let t ← checker t
  let (proxy,t) ← init t
  let t ← take [.word "new",.word "Proxy",.lp,.word obj,.comma,
    .word "new",.word "Proxy",.lp,.word handler,.comma,.word check,.rp,.rp,.semi] t
  let (result,t) ← init t
  guard (unique [log,obj,handler,check,proxy,result])
  let t ← take [.word "Object",.dot,.word "getOwnPropertyDescriptors",.lp,.word proxy,
    .rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word log,.comma] t
  let (expected,tail) ← text t
  let [] ← assertionEnd tail | none
  return ⟨input,⟨start,keys,own,[]⟩,expected⟩

end JsProof.Test262.EnumerateTrapMap
