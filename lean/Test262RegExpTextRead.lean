import Test262RegExpTextTerms

/-! A fresh primitive binding followed by a nonempty sequence
of String and RegExp method assertions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText
open RegExpNameScan (Tokens Reader)
abbrev lexAll := RegExpSetScan.lexAll

def Parser.row (k : String) : Reader Row
  | .word "assert" :: .lp :: xs => literalCall k true xs
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs =>
    literalCall k false xs <|> textCall k xs
  | _ => none

def Parser.rows (k : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | n+1,ts => do
    let (x,tail) ← row k ts
    return x :: (← rows k n tail)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  let (b,xs) ← Parser.binding ts
  guard (!xs.isEmpty)
  return ⟨b,← Parser.rows b.name xs.length xs⟩

end JsProof.Test262.RegExpText
