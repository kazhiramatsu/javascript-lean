import Test262FunctionMembershipDirectRead

/-! The third wrapper uses the second wrapper as its bound receiver, while its bind expression still uses the first as target. The only proxy literal returns a fresh unflagged regular expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def bind (id target self : String) :=
  take [.word "let",.word id,.eq,.word target,.dot,.word "bind",.lp,.word self,.rp,.semi]

def boundCheck (name : String) :=
  compare (builtinCall ++ [.word name,.comma,.word "instance",.rp])

def wrappersTest : Reader := fun ts => do
  let t ← take [.word "let",.word "bindme",.eq,.lc,.word "x",.colon,.word "function",
    .lp,.rp,.lc,.rc,.rc,.semi,.word "let",.word "instance",.eq,.word "new",.word "bindme",
    .dot,.word "x",.lp,.rp,.semi,.word "let",.word "xOuter",.eq,.word "bindme",
    .dot,.word "x",.semi] ts
  let t ← bind "bound" "xOuter" "bindme" t
  let t ← bind "doubleBound" "bound" "bindme" t
  let t ← bind "tripleBound" "bound" "doubleBound" t
  let (a,t) ← boundCheck "bound" t
  let (b,t) ← boundCheck "doubleBound" t
  let (c,t) ← boundCheck "tripleBound" t
  return (.bindings a b c,t)

def propertyTest : Reader := fun ts => do
  let t ← take [.word "let",.word "desc",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word "Function",.dot,.word "prototype",.comma] ts
  let (b,t) ← compare [.word "desc",.dot,.word "configurable"]
    (← take (symPath ++ [.rp,.semi]) t)
  return (.configurable b,t)

def proxyTest : Reader := fun ts => do
  let (b,t) ← throwsBlock ts
  let t ← finish (← take [.word "var",.word "fun",.eq,.word "function",.lp,.rp,.lc,.rc] t)
  let t ← take [.word "var",.word "p",.eq,.word "new",.word "Proxy",.lp,.word "fun",.comma,.lc,
    .word "get",.lp,.word "target",.comma,.word "key",.rp,.lc,.word "return"] t
  let t ← take [.word "#regexp",.semi,.rc,.rc,.rp,.semi,.word "fun",.word "instanceof",
    .word "p",.semi,.rc,.rp,.semi] (← tight t)
  return (.invalidProxy b,t)

end JsProof.Test262.FunctionMembership
