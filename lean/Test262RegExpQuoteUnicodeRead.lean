import Test262RegExpQuoteUnicodeRun

/-! A single Script var receives one or more direct eval results.
Every generated literal keeps the Unicode flag of its source. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuoteUnicode
open TypedArrayBrands (Reader Tokens)
abbrev lexAll := RegExpDelimiterScan.lexAll

def groups (name : String) : Nat → Tokens → Option (List Group)
  | _,[] => some []
  | n+1,.word lhs :: .gt :: rest => do
    guard (name = lhs)
    let (s,ts) ← RegExpQuote.Parser.expression [117] rest
    guard (s.direct && (compile s.args.pattern s.args.code).isSome)
    let (rs,xs) ← RegExpQuote.Parser.rows name (ts.length+1) ts
    guard (!rs.isEmpty)
    return ⟨s,rs⟩ :: (← groups name n xs)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "var" :: .word name :: .semi :: xs := ts.map Lex.Token.kind | none
  guard (Realm.scriptIdentifier name)
  let gs ← groups name xs.length xs
  guard (!gs.isEmpty)
  return ⟨name,gs⟩

end JsProof.Test262.RegExpQuoteUnicode
