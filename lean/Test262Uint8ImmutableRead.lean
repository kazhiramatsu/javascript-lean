import Test262Uint8ImmutableProgram

/-!
The helper has an explicit constructor array and factory filter. Both getter bodies and calls, the fresh empty log before the second probe, the compared elements, and all assertion positions are checked. Assertion messages are side-effect-free String literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Immutable
open JsProof.Values JsProof.Objects
open TypedArrays.Immutable (World)
open ByteConversions (Column)
open TypedImmutableGate (Prepared Built full slots column usable Converted)
open Uint8Guard (Method)

open JsProof.Test262.Runtime (Tokens)
open Uint8Store.Read (Parser take bind array text str Parts compare asserts)
namespace Read

def setup (field : String) : Parts :=
  [.word "get",.word field,.lp,.rp,.lc,
   .word "calls",.dot,.word "push",.lp,str ("get options." ++ field),.rp,.semi,
   .word "return",.word "undefined",.semi,.rc,.comma]

def getters : Parts :=
  bind "options" ++ [.lc] ++ setup "alphabet" ++ setup "lastChunkHandling" ++ [.rc,.semi]

def variant : Parser Kind
  | ⟨.word "var",_⟩::⟨.word "calls",_⟩::⟨.eq,_⟩::⟨.lb,_⟩::⟨.rb,_⟩::⟨.semi,_⟩::rest =>
    some (.base64,rest)
  | ts => some (.hex,ts)

def endCheck (ts : Tokens) : Option Tokens := do
  let (_,ts) ← text (← take [.comma] ts)
  take [.rp,.semi] ts

def probe (k : Kind) : Parser Probe := fun ts => do
  let preamble := asserts "throws" ++ [.word "TypeError",.comma,.word "function",.lp,.rp,.lc,
    .word "ta",.dot,.word k.method.key,.lp]
  let (s,ts) ← text (← take preamble ts)
  let ts ← take (if k = .base64 then [.comma,.word "options"] else []) ts
  let ts ← endCheck (← take [.rp,.semi,.rc] ts)
  let ts ← if k = .base64 then do
      endCheck (← take (compare ++ [.word "calls",.comma,.lb,.rb]) ts)
    else pure ts
  let (ys,ts) ← array text (← take (compare ++ [.word "ta",.comma,.word "new",.word "TA",.lp]) ts)
  return (⟨s,ys.map Datum.text⟩,← endCheck (← take [.rp] ts))

def header : Parts :=
  [.word "testWithAllTypedArrayConstructors",.lp,.lp,.word "TA",.comma,.word "makeCtorArg",.rp]

def footer : Parts :=
  [.rc,.comma,.lb,.word "Uint8Array",.rb,.comma,.lb,str "immutable",.rb,.rp,.semi]

end Read

def lex := Uint8Guard.lex

def parse (ts : Tokens) : Option Program := do
  let ⟨.arrow,false⟩::⟨.lc,_⟩::ts ← take Read.header ts | none
  let (k,ts) ← Read.variant ts
  let (seed,ts) ← array text (← take (bind "ta" ++
    [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]) ts)
  let ts ← take [.rp,.rp,.semi] ts
  let ts ← if k = .base64 then Uint8Guard.Read.consume false Read.getters ts else pure ts
  let (first,ts) ← Read.probe k ts
  let ts ← if k = .base64 then take [.word "calls",.eq,.lb,.rb,.semi] ts else pure ts
  let (second,ts) ← Read.probe k ts
  let [] ← take Read.footer ts | none
  return ⟨k,seed.map Datum.text,first,second⟩

end JsProof.Test262.Uint8Immutable
