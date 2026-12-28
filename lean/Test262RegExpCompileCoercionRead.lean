import Test262RegExpCompileCoercionTerms

/-! Parse the whole script, including cursor observations after
the throwing calls. A command consumes its own complete callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileCoercion
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)

def command (s : Setup) : Reader Command
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => thrown s xs
  | ts => do
    let (.action a,rest) ← RegExpRecompile.Parser.command s.subject ts | none
    return (.run a,rest)

def body (s : Setup) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | n+1,ts => do
    let (c,tail) ← command s ts
    return c :: (← body s n tail)
  | 0,_ => none

def invokes : Command → Bool
  | .fail _ => true
  | _ => false

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (s,xs) ← Parser.setup (ts.map Lex.Token.kind)
  let cs ← Parser.body s xs.length xs
  guard (cs.any Parser.invokes)
  return ⟨s,cs⟩

end JsProof.Test262.RegExpCompileCoercion
