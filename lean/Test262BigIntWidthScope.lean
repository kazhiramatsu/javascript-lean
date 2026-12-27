import Test262BigIntWidthRead

/-! Require protected and pairwise distinct declaration names. A
handler may close over an earlier counter or the previously declared
error constructor. No free identifiers cross the Script boundary. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.BigIntWidth.Parser
open TypedArrayBrands (Reader Tokens)

def functions (env : Scope) : Reader Scope
  | .word "function" :: .word poison :: .lp :: .rp :: .lc ::
      .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi :: .rc ::
      .word "function" :: .word custom :: .lp :: .rp :: .lc :: .rc :: xs => do
    guard (env.poison.isNone && env.fresh poison && env.fresh custom && poison != custom)
    return ({env with poison := some poison,custom := some custom},xs)
  | _ => none

def declaration (env : Scope) : Reader Scope
  | .word "var" :: .word name :: .gt :: .decimal 0 :: .semi :: xs => do
    guard (env.fresh name && env.counter.isNone)
    return ({env with counter := some name},xs)
  | .word "var" :: .word name :: .gt :: .lc :: xs => do
    guard (env.fresh name)
    let (obj,.semi :: rest) ← fields env 3 {} xs | none
    return ({env with objects := (name,obj) :: env.objects},rest)
  | xs => functions env xs

def script : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,xs => do
    if let some (next,tail) := declaration env xs then
      return ← script n next tail
    let (stmt,tail) ← statement env xs
    return stmt :: (← script n env tail)

end JsProof.Test262.BigIntWidth.Parser
