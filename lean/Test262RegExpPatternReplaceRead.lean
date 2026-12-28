import Test262RegExpPatternReplaceRun

/-! Consume a full Script with a string replacement template, a
literal regexp and one SameValue assertion. A partial parse or
an unresolved identifier cannot produce a verified program. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpPatternReplace
open TypedArrayBrands (Reader Tokens)

def query : Reader Query
  | .text s :: .dot :: .word m :: .lp :: .word p :: .comma :: .text t :: .rp :: tail => do
    guard (m = "replace" ∨ m = "replaceAll")
    let rx ← RegExpPatternSource.literal p
    guard (m = "replace" ∨ rx.flags.contains 103)
    return (⟨⟨decide (m = "replaceAll"),s,t⟩,rx⟩,tail)
  | _ => none

def finish : Tokens → Bool
  | [.rp,.semi] | [.comma,.text _,.rp,.semi] => true
  | _ => false

def statement : Tokens → Option Program
  | .word "var" :: .word x :: .gt :: ts => do
    let (q,.semi :: .word "var" :: .word y :: .gt :: .text target :: .semi :: rest) ← query ts | none
    guard (Realm.scriptIdentifier x && Realm.scriptIdentifier y && fresh (some (x,y)))
    let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a :: .comma :: .word b :: tail := rest | none
    guard (a = x ∧ b = y ∧ finish tail)
    return ⟨some (x,y),q,target⟩
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (q,.comma :: .text target :: rest) ← query ts | none
    guard (finish rest)
    return ⟨none,q,target⟩
  | _ => none

abbrev lexAll := RegExpDelimiterScan.lexAll

def parse (ts : Lex.Tokens) := statement (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpPatternReplace
