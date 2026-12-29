import Test262JSONWrapperRun

/-! The inherited setter and all the observations of the callback's
this value are mandatory. Every expected value is read independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONWrapper
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := JSONReviver.lexAll

def flag : Reader Bool
  | .word "true" :: ts => some (true,ts)
  | .word "false" :: ts => some (false,ts)
  | _ => none

def close : Input → Option Input
  | .comma :: .rc :: ts | .rc :: ts => some ts
  | _ => none

def inherited (ts : Input) : Option Input := do
  let ts ← consume [.word "Object",.dot,.word "defineProperty",.lp,.word "Object",.dot,
    .word "prototype",.comma,.str [],.comma,.lc,.word "set",.colon,.word "function",
    .lp,.rp,.lc,.word "throw",.word "new",.word "Test262Error",.lp] ts
  let ts := match ts with
    | .str _ :: rest => rest
    | _ => ts
  let ts ← close (← consume [.rp,.semi,.rc] ts)
  consume [.rp,.semi] ts

def same (ts : Input) := consume [.word "assert",.dot,.word "sameValue",.lp] ts

def parse (tokens : Runtime.Tokens) : Option Program := do
  let .word "var" :: .word name :: .semi :: ts ← inherited (← JSONReviver.separated tokens)
    | none
  guard (BoundInvocation.identifier name)
  let .str body :: ts ← consume [.word "JSON",.dot,.word "parse",.lp] ts | none
  let ts ← consume [.comma,.word "function",.lp,.rp,.lc,.word name,.eq,.word "this",
    .semi,.rc,.rp,.semi] ts
  let .word "typeof" :: .word localName :: .comma :: .str tag :: ts ← same ts | none
  guard (name = localName)
  let ts ← consume [.word "Object",.dot,.word "getPrototypeOf",.lp,.word name,.rp,
    .comma,.word "Object",.dot,.word "prototype"] (← same (← finish ts))
  let .number count :: ts ← consume [.word "Object",.dot,.word "getOwnPropertyNames",
    .lp,.word name,.rp,.dot,.word "length",.comma] (← same (← finish ts)) | none
  let ts ← consume [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp,
    .word name,.rp,.rp,.semi] (← finish ts)
  let .number value :: ts ← consume [.word "verifyProperty",.lp,.word name,.comma,
    .str [],.comma,.lc,.word "value",.colon] ts | none
  let (w,ts) ← flag (← consume [.comma,.word "writable",.colon] ts)
  let (e,ts) ← flag (← consume [.comma,.word "enumerable",.colon] ts)
  let (c,ts) ← flag (← consume [.comma,.word "configurable",.colon] ts)
  let [.rp,.semi] ← close ts | none
  return ⟨body,tag,count,value,w,e,c⟩

end JsProof.Test262.JSONWrapper
