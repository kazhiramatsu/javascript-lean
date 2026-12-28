import Test262RegExpNameReplaceRun
import Test262RegExpNameAccessTerms

/-! Accept complete SameValue assertions on direct Symbol.replace
calls. Require an actual computed well-known symbol lookup, a full
RegExp literal and distinct operands for subject and substitution. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameReplace
abbrev lexAll := RegExpNameScan.lexAll
open RegExpNameAccess.Parser (endAssert)
open RegExpNameScan (Reader Tokens)

def row : Reader Row
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .literal p f ::
    .lb :: .word "Symbol" :: .dot :: .word "replace" :: .rb ::
    .lp :: .text s :: .comma :: .text replacement :: .rp :: .comma :: .text expected ::
    rest => do
      guard (compile p f).isSome
      return (⟨⟨p,f,s,replacement⟩,expected⟩,(← endAssert rest).2)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (r,tail) ← row ts
    return r :: (← rows n tail)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  rows ts.length ts

end JsProof.Test262.RegExpNameReplace
