import Test262JSONStringProxyRealmRun

/-! One fresh host realm, with either a direct lookup of Proxy or a
saved reference to the foreign global. Both spellings preserve the
distinction between the constructors accepted by assert.throws. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONStringProxyRealm
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)

abbrev lexAll := JSONStringProxy.lexAll

def factory : Reader (String × Option String)
  | .word "var" :: .word first :: .eq :: ts => do
    guard (BoundInvocation.identifier first)
    let ts ← consume [.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,.word "global"] ts
    match ts with
    | .dot :: .word "Proxy" :: .semi :: tail => return ((first,none),tail)
    | .semi :: .word "var" :: .word alias :: .eq :: ts =>
      guard (BoundInvocation.distinct [first,alias])
      return ((alias,some first),← consume [.word first,.dot,.word "Proxy",.semi] ts)
    | _ => none
  | _ => none

def expectation (saved : Option String) : Reader Bool
  | .word "TypeError" :: ts => some (false,ts)
  | .word name :: .dot :: .word "TypeError" :: ts =>
    if saved = some name then some (true,ts) else none
  | _ => none

def parse (tokens : Runtime.Tokens) : Option Program := do
  let ((ctor,saved),.word "var" :: .word name :: .eq :: ts) ←
    factory (← JSONReviver.separated tokens) | none
  guard (saved ≠ some name)
  let ((.make _ target .blank (.revoked true),_),ts) ←
    JSONStringProxy.creation ctor true [] name ts | none
  let (remote,ts) ← expectation saved (← consume [.word "assert",.dot,.word "throws",.lp] ts)
  let ts ← consume [.comma,.word "function",.lp,.rp,.lc,.word "JSON",.dot,.word "stringify",.lp] ts
  let (input,ts) ← JSONStringProxy.term [] 32 ts
  let ts ← consume [.comma,.word name,.dot,.word "proxy",.rp,.semi,.rc] ts
  let [] ← PrototypeGlobals.finish ts | none
  return ⟨name,target,input,remote⟩

end JsProof.Test262.JSONStringProxyRealm
