import Test262RegExpFactoryRun
import Test262RegExpModifierRead
import Test262GlobalNames

/-! Both literal sites require a literal token and an explicit
semicolon. The scanner disallows a line break after return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpFactory.Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

def literal : Reader RegExpModifier.Source
  | .word pat :: .semi :: ts => do
    let (s,[]) ← RegExpModifier.Parser.source [.word pat] | none
    guard (!s.construct)
    return (s,ts)
  | _ => none

def compare : Reader Bool
  | .word "assert" :: .dot :: .word "notSameValue" :: .lp :: xs => some (false,xs)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => some (true,xs)
  | _ => none

def calls (f : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let (same,.word left :: .lp :: .rp :: .comma :: .word right :: .lp :: .rp :: xs) ←
    compare ts | none
  guard (left = f ∧ right = f)
  return (same,← close none xs)

def slots (a : String) (ts : Tokens) : Option (Nat × Nat × Bool) := do
  let (same,.word left :: .lb :: .decimal j :: .rb :: .comma ::
      .word right :: .lb :: .decimal k :: .rb :: xs) ← compare ts | none
  guard (left = a ∧ right = a)
  let [] ← close none xs | none
  return (j,k,same)

def loopHeader : Reader (String × Nat)
  | .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
      .word test :: .logical .coalesce :: .decimal n :: .semi ::
      .question :: .word update :: .rp :: .lc :: xs => do
    guard (Realm.scriptIdentifier i)
    guard (test = i ∧ update = i ∧ n ≤ 128)
    return ((i,n),xs)
  | _ => none

end JsProof.Test262.RegExpFactory.Parser
