import Test262Reflexivity
import Test262ProxyRevoke

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ProxyRevoke.Checks
open Objects Values





open Objects.Proxies

def foreignScript (directive revoke ending wanted : String) :=
  "var other=$262.createRealm();var F=other.evalScript(`(function(){" ++ directive ++
  "var proxyObj=Proxy.revocable(function(){},{});var proxy=proxyObj.proxy;" ++
  "var revoke=proxyObj.revoke;" ++ revoke ++ "return " ++ ending ++ "proxy();})`);" ++
  "assert.throws(" ++ wanted ++ ",function(){F();});"

def accepts (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

def permitted := "other.global.TypeError"
example : accepts (foreignScript "" "revoke();" "" permitted) = true := by kernel_rfl
example : accepts (foreignScript "'use strict';" "revoke();" "" permitted) = false := by kernel_rfl
example : accepts (foreignScript "" "revoke();" "" "TypeError") = false := by kernel_rfl
example : accepts (foreignScript "" "" "" permitted) = false := by kernel_rfl
example : accepts (foreignScript "" "revoke();" "/*\n*/" permitted) = false := by kernel_rfl
example : thisForName (foreign ⟨false,false,true⟩) ≠ thisForName (foreign ⟨false,true,true⟩) := by decide
example : tail (foreign ⟨false,false,true⟩) = false := rfl
example : tail (foreign ⟨false,true,true⟩) = true := rfl

#print axioms JsProof.Objects.Proxies.Forward.Revocation.after_revocation
#print axioms JsProof.Objects.Proxies.Forward.Revocation.twice
#print axioms JsProof.Test262.ProxyRevoke.post_error
#print axioms JsProof.Test262.ProxyRevoke.linked
#print axioms JsProof.Test262.ProxyRevoke.passStrict
end JsProof.Test262.ProxyRevoke.Checks
