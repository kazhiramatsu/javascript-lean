import Test262ProxyLineageRun
import Test262ProxyPrototypeTerms

/-! Direct method calls on plain objects and arrays, with a fresh
proxy argument. The getPrototypeOf callback can return its formal,
the receiver binding, or null. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyLineage
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name)
open ProxyOrigin.Read (sameLine)

abbrev lexAll := ProtoRealm.lexAll

def declare (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "var"] t)
  guard (x != "Proxy" && x != "assert" && x != "allowProxyTraps")
  return (x,← take [.eq] t)

def receiver : Reader Bool
  | ⟨.lb,_⟩ :: ⟨.rb,_⟩ :: t => some (true,t)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (false,t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (owner,t) ← declare ts
  let (array,t) ← receiver t
  let (h,t) ← declare (← take [.semi] t)
  let (x,t) ← name (← take [.word "allowProxyTraps",.lp,.lc,
    .word "getPrototypeOf",.colon,.word "function",.lp] t)
  let t ← take [.rp,.lc,.word "return"] t
  sameLine t
  let (y,t) ← word t
  guard (y == owner || y == x || y == "null")
  let t ← take [.semi,.rc] t
  let t := (take [.comma] t).getD t
  let (p,t) ← declare (← take [.rc,.rp,.semi] t)
  guard (h != owner && h != p && p != owner)
  let t ← take [.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.word h,.rp,.semi] t
  let (b,t) ← word (← take [.word "assert",.dot,.word "sameValue",.lp,.word owner,
    .dot,.word "isPrototypeOf",.lp,.word p,.rp,.comma] t)
  guard (b == "true" || b == "false")
  let [] ← take [.rp,.semi] t | none
  return ⟨owner,array,h,x,(if y == "null" then none else some y),p,b == "true"⟩

end JsProof.Test262.ProxyLineage
