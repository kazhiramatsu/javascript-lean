import Test262RegExpPartsRun

/-! Read direct literal calls and borrowed calls with primitive
receivers. The existing argument parser preserves subject-before-limit
order, the outer variable's identity and omitted operands. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpParts.Parser
open TypedArrayBrands (Tokens Reader)
open RegExpWord.Parser (fresh)
open RegExpProtocol (Operand)
open RegExpProtocol.Parser (computed error)
open RegExpSubstitution.Parser (arguments borrowed)
open RegExpItems.Parser (goal)
open RegExpItems (Goal)
open BigIntMethod.Parser (blockEnd close)

def fixed := ["undefined","NaN","Infinity","TypeError","Test262Error"] ++ RegExpItems.Parser.fixed

def application (ref : Option String) : Reader (Target × Operand × Operand)
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => do
    let .dot :: .word "call" :: .lp :: tail ← computed .split xs | none
    let ((.borrowed v,arg,lim),rest) ← borrowed none tail | none
    return ((.borrowed v,arg,lim),rest)
  | .word spelling :: xs => do
    let p ← literal spelling
    let .lp :: tail ← computed .split xs | none
    let ((_,arg,lim),rest) ← arguments (.literal p.parsed) ref tail
    return ((.direct p,arg,lim),rest)
  | _ => none

def failure (ref : Option String) : Reader Row
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((target,arg,lim),tail) ← application ref xs
    return (⟨target,arg,lim,.failure (← error name)⟩,← close none (← blockEnd tail))
  | _ => none

def goals (result : String) : Nat → Reader (List Goal)
  | k+1,.word "assert" :: xs => do
    let (g,tail) ← goal result (.word "assert" :: xs)
    let (gs,last) ← goals result k tail
    return (g :: gs,last)
  | _,xs => some ([],xs)

def success (ref : Option String) (result : String) (ts : Tokens) : Option (Row × Tokens) := do
  let ((target,arg,lim),.semi :: xs) ← application ref ts | none
  let (g,tail) ← goal result xs
  let (gs,last) ← goals result tail.length tail
  return (⟨target,arg,lim,.array (g :: gs)⟩,last)

end JsProof.Test262.RegExpParts.Parser
