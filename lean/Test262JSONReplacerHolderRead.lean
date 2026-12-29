import Test262JSONReplacerHolderRun

/-! Both bindings and the inherited setter are checked before the
call. All observations are required, in source order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.JSONReplacerHolder
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JSONWrapper (inherited flag close same)

abbrev lexAll := JSONReviver.lexAll

def invokeWith (ts : Input) : Option ((String × String) × Input) := do
  let .word "var" :: .word value :: .eq :: .lc :: .rc :: .semi ::
    .word "var" :: .word wrapper :: .semi :: ts := ts | none
  guard (BoundInvocation.distinct [value,wrapper])
  let ts ← consume [.word "JSON",.dot,.word "stringify",.lp,.word value,.comma,
    .word "function",.lp,.rp,.lc,.word wrapper,.eq,.word "this",.semi,.rc,.rp,.semi] ts
  return ((value,wrapper),ts)

def parse (tokens : Runtime.Tokens) : Option Program := do
  let ((value,name),ts) ← invokeWith (← inherited (← JSONReviver.separated tokens))
  let .str tag :: ts ← consume [.word "typeof",.word name,.comma] (← same ts) | none
  let ts ← consume [.word "Object",.dot,.word "getPrototypeOf",.lp,.word name,.rp,
    .comma,.word "Object",.dot,.word "prototype"] (← same (← finish ts))
  let .number count :: ts ← consume [.word "Object",.dot,.word "getOwnPropertyNames",
    .lp,.word name,.rp,.dot,.word "length",.comma] (← same (← finish ts)) | none
  let ts ← consume [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp,
    .word name,.rp,.rp,.semi] (← finish ts)
  let ts ← consume [.word "verifyProperty",.lp,.word name,.comma,.str [],.comma,.lc,
    .word "value",.colon,.word value] ts
  let (w,ts) ← flag (← consume [.comma,.word "writable",.colon] ts)
  let (e,ts) ← flag (← consume [.comma,.word "enumerable",.colon] ts)
  let (c,ts) ← flag (← consume [.comma,.word "configurable",.colon] ts)
  let [.rp,.semi] ← close ts | none
  return ⟨tag,count,w,e,c⟩

end JsProof.Test262.JSONReplacerHolder
