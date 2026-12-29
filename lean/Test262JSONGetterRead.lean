import Test262JSONGetterRun

/-! Name binding for the captured getter. Restrict the callback to
a single definition on its receiver followed by normal fallthrough. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONGetter
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := JSONReviver.lexAll

def raiseBody (ts : Input) : Option Input :=
  consume [.lc,.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] ts

def parseCall (error : String) (ts : Input) : Option Input :=
  consume [.word "assert",.dot,.word "throws",.lp,.word error,.comma,
    .word "function",.lp,.rp,.lc,.word "JSON",.dot,.word "parse",.lp] ts

def parse (tokens : Runtime.Tokens) : Option Program := do
  let .word "var" :: .word fn :: .eq :: ts ← JSONReviver.separated tokens | none
  guard (BoundInvocation.identifier fn)
  let .semi :: ts ← raiseBody (← consume [.word "function",.lp,.rp] ts) | none
  let .str source :: ts ← parseCall "Test262Error" ts | none
  let ts ← consume [.comma,.word "function",.lp,.rp,.lc,.word "Object",.dot,
    .word "defineProperty",.lp,.word "this",.comma] ts
  let .str k :: ts := ts | none
  let ts ← consume [.comma,.lc,.word "get",.colon,.word fn,.rc,.rp,.semi,.rc,.rp,.semi,.rc] ts
  let [] ← finish ts | none
  return ⟨source,k⟩

end JsProof.Test262.JSONGetter
