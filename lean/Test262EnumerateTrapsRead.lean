import Test262EnumerateTrapsSyntax

/-!
Close all binding and callback references. A successful parse consumes
every assertion, including the handler presence test and the receiver
comparison inside the get callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTraps
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input)
open Values (Text)
namespace Read
open ProtoRealm.Read (take)
open ProxyCall.Read (init)

def unique : List String → Bool
  | [] => true
  | x::xs => !xs.contains x && unique xs

def active (log : String) (t : Tokens) : Option Program := do
  let (start,t) ← text t
  let (obj,t) ← init (← take [.semi] t)
  let (input,t) ← target t
  let (handler,t) ← init (← take [.semi] t)
  let (getter,proxy,t) ← outerGet log obj (← take [.word "allowProxyTraps",.lp,.lc] t)
  let (own,t) ← outerOwn log obj t
  let (keys,t) ← outerKeys log obj t
  let (check,t) ← init t
  let t ← checker t
  let t ← take [.word "var",.word proxy,.eq,.word "new",.word "Proxy",.lp,.word obj,.comma,
    .word "new",.word "Proxy",.lp,.word handler,.comma,.word check,.rp,.rp,.semi] t
  let (result,t) ← init t
  guard (unique [log,obj,handler,check,proxy,result])
  let (api,t) ← Test262.Enumerate.Read.method t
  let t ← take [.lp,.word proxy,.rp,.semi,.word "assert",.dot,.word "sameValue",
    .lp,.word log,.comma] t
  let (expected,t) ← text t
  let [] ← take [.comma,.word log,.rp,.semi] t | none
  return .logging input ⟨start,keys,own,getter⟩ api expected
end Read

def parse (ts : Tokens) : Option Program := do
  let (log,t) ← ProxyCall.Read.init ts
  if (ProtoRealm.Read.take [.lb] t).isSome then return ← Read.passive log t
  Read.active log t
end JsProof.Test262.EnumerateTraps
