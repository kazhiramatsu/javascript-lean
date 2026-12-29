import Test262JSONIgnoredKeysRun

/-! One get trap and a list of ignored replacer items. The strict
inequality token and the restricted throw/return positions are checked
before matching any declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONIgnoredKeys
open BoundInvocation (Input Reader)
open PrototypeGlobals (finish)
open PrototypeGuards (consume)
open JSONWrapper (close)

abbrev lexAll := JSONForwardReplace.lexAll

def element : Reader Item
  | .word "true" :: ts => some (.flag true,ts)
  | .word "false" :: ts => some (.flag false,ts)
  | .word "null" :: ts => some (.empty,ts)
  | .word "undefined" :: ts => some (.absent,ts)
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol,ts)
  | .lc :: .word "toString" :: ts => do
    let .str text :: .semi :: .rc :: ts ←
      consume [.colon,.word "function",.lp,.rp,.lc,.word "return"] ts | none
    return (.method text,← close ts)
  | _ => none

def items : Nat → Reader (List Item)
  | 0,_ => none
  | _+1,.rb :: ts => some ([],ts)
  | n+1,ts => do
    let (v,ts) ← element ts
    match ts with
    | .rb :: rest => return ([v],rest)
    | .comma :: rest =>
      let (tail,rest) ← items n rest
      return (v::tail,rest)
    | _ => none

def parse (tokens : Runtime.Tokens) : Option Program := do
  let .word "var" :: .word obj :: .eq :: ts ← JSONReviver.separated tokens | none
  let ts ← consume [.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "get",
    .colon,.word "function",.lp] ts
  let .word t :: .comma :: .word k :: .rp :: .lc :: ts := ts | none
  guard (BoundInvocation.distinct [t,k])
  let .str allowed :: .rp :: ts ← consume [.word "if",.lp,.word k,.word "#strictNe"] ts | none
  let .rc :: ts ← JSONGetter.raiseBody ts | none
  let .rp :: .semi :: .word "var" :: .word keys :: .eq :: .lb :: ts ← close ts | none
  guard (BoundInvocation.distinct [obj,keys])
  let (list,.semi :: ts) ← items 257 ts | none
  let .str expected :: ts ← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word "JSON",.dot,.word "stringify",.lp,.word obj,.comma,.word keys,.rp,.comma] ts | none
  guard (← finish ts).isEmpty
  return ⟨allowed,list,expected⟩

end JsProof.Test262.JSONIgnoredKeys
