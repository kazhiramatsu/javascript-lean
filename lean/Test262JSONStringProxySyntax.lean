import Test262JSONStringProxyRun

/-! Read handlers independently of the expected outcome. The index
handler branches on the length string and applies Number to every
other key. The object handler has three separately checked bodies.
It can return a value distinct from the descriptor's value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONStringProxy
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open GeneratorMeta (ascii)
open JSONStringValue (Term)

abbrev lexAll := NumberRange.lexAll

def close : Input → Option Input
  | .rc :: tail | .comma :: .rc :: tail => some tail
  | _ => none

def flag : Reader Bool
  | .word "true" :: ts => some (true,ts)
  | .word "false" :: ts => some (false,ts)
  | _ => none

def indexing (ts : Input) : Option (Style × Input) := do
  let .word target :: .comma :: .word key :: ts ←
    consume [.word "get",.colon,.word "function",.lp] ts | none
  guard (BoundInvocation.distinct [target,key])
  let .number n :: ts ← consume [.rp,.lc,.word "if",.lp,.word key,.same,.str (ascii "length"),
    .rp,.word "return"] ts | none
  guard (n ≤ 4096)
  let ts ← consume [.semi,.word "return",.word "Number",.lp,.word key,.rp,.semi,.rc] ts
  return (.index n,← close ts)

def objectStyle (ts : Input) : Option (Style × Input) := do
  let .number v :: ts ← consume [.word "getOwnPropertyDescriptor",.colon,.word "function",
    .lp,.rp,.lc,.word "return",.lc,.word "value",.colon] ts | none
  let (w,ts) ← flag (← consume [.comma,.word "writable",.colon] ts)
  let (e,ts) ← flag (← consume [.comma,.word "enumerable",.colon] ts)
  let (c,ts) ← flag (← consume [.comma,.word "configurable",.colon] ts)
  let .number r :: ts ← consume [.rc,.semi,.rc,.comma,.word "get",.colon,.word "function",
    .lp,.rp,.lc,.word "return"] ts | none
  let ts ← consume [.semi,.rc,.comma,.word "ownKeys",.colon,.word "function",.lp,.rp,.lc,
    .word "return",.lb] ts
  let (ks,.semi :: .rc :: ts) ← JSONReviver.names 257 ts | none
  return (.object ks r v w e c,← close ts)

def handlerStyle : Reader Style
  | .lc :: .rc :: ts => some (.blank,ts)
  | .lc :: ts => indexing ts <|> objectStyle ts
  | _ => none

abbrev Env := List (String × Form)

def reference (env : Env) : Reader Term
  | .word name :: ts => do
    let (_,form) ← env.find? (fun p => p.1 == name)
    let rest ← match form with
      | .direct => some ts
      | .revoked _ => consume [.dot,.word "proxy"] ts
    return (.variableRef name,rest)
  | _ => none

def term (env : Env) : Nat → Reader Term
  | 0,_ => none
  | n+1,.lb :: ts => do
    let (xs,rest) ← JSONStringify.cells (term env n) 513 ts
    return (.array xs,rest)
  | n+1,.lc :: ts => do
    let (fields,rest) ← JSONStringify.fields (term env n) 513 ts
    return (.record fields,rest)
  | _+1,ts => do
    if let some (v,rest) := JSONDirect.literal ts then return (.literal v,rest)
    reference env ts

def compatible : Style → Term → Bool
  | .blank,.array _ | .blank,.record _ | .blank,.variableRef _ => true
  | .index _,.array _ | .object ..,.record [] => true
  | _,_ => false

def arguments (env : Env) (ts : Input) : Option (JSONStringify.Args × Input) := do
  let ts ← consume [.word "JSON",.dot,.word "stringify",.lp] ts
  let (value,ts) ← term env 32 ts
  if let .rp :: tail := ts then return ({value},tail)
  let .comma :: tail := ts | none
  let (replacer,.rp :: tail) ← reference env tail | none
  return ({value,replacer},tail)

end JsProof.Test262.JSONStringProxy
