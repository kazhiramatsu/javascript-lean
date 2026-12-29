import Test262JSONReviverRun

/-! Preserve line terminators at restricted productions and check
all references to the array, the callback and its two parameters.
The order profile requires compareArray.js. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONReviver
open Values (Text)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := JSONDirect.lexAll

def separated : Runtime.Tokens → Option Input
  | [] => some []
  | ⟨.word name,_⟩ :: (next :: rest) => do
    guard (!((name == "throw" || name == "return") && next.line))
    return .word name :: (← separated (next :: rest))
  | t :: rest => do return t.lexeme :: (← separated rest)

def names : Nat → Reader (List Text)
  | 0,_ => none
  | _+1,.rb :: rest => some ([],rest)
  | _+1,.str s :: .rb :: rest => some ([s],rest)
  | fuel+1,.str s :: .comma :: tail => do
    let (ss,tail) ← names fuel tail
    return (s::ss,tail)
  | _,_ => none

def ordered : Input → Option Program
  | .word "var" :: .word arrayName :: ts => do
    let .word fn :: .lp :: .word key :: .comma :: .word value :: ts ←
      consume [.eq,.lb,.rb,.semi,.word "function"] ts | none
    guard (BoundInvocation.distinct [arrayName,fn,key,value])
    let ts ← consume [.rp,.lc,.word arrayName,.dot,.word "push",.lp,.word key,.rp,.semi,
      .word "return",.word value,.semi,.rc] ts
    let .str body :: ts ← consume [.word "JSON",.dot,.word "parse",.lp] ts | none
    let ts ← consume [.comma,.word fn,.rp,.semi,.word "assert",.dot,.word "compareArray",
      .lp,.word arrayName,.comma,.lb] ts
    let (keys,ts) ← names (ts.length+1) ts
    let [] ← finish ts | none
    return ⟨body,some keys⟩
  | _ => none

def throwing (ts : Input) : Option Program := do
  let ts ← consume [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",
    .comma,.word "function",.lp,.rp,.lc] ts
  let .str body :: ts ← consume [.word "JSON",.dot,.word "parse",.lp] ts | none
  let ts ← consume [.comma,.word "function",.lp,.rp,.lc,.word "throw",.word "new",
    .word "Test262Error",.lp,.rp,.semi,.rc,.rp,.semi,.rc] ts
  let [] ← finish ts | none
  return ⟨body,none⟩

def parse (tokens : Runtime.Tokens) : Option Program := do
  let ts ← separated tokens
  ordered ts <|> throwing ts

end JsProof.Test262.JSONReviver
