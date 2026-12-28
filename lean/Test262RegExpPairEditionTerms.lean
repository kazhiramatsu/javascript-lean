import Test262RegExpPairEditionRun

/-! The dotted and indexed ordinary accesses share the existing
Unicode exec grammar. Only numeric pairs made by array literals
can supply compareArray expectations in this diagnostic. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpPairEdition.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

def goal (rx subject result : String) (s : Values.Text) : Reader Goal
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word out ::
      .dot :: .word "indices" :: .dot :: .word "length" :: .comma :: ts => do
    guard (out = result)
    let (d,tail) ← BoxedMethod.Parser.literal ts
    return (.length d,← close none tail)
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word out ::
      .dot :: .word "indices" :: .lb :: .decimal n :: .rb :: .comma ::
      .lb :: .decimal a :: .comma :: .decimal b :: .rb :: ts => do
    guard (out = result)
    guard (n < Objects.Arrays.maxLength)
    guard (a ≤ Objects.ArraySearch.limit ∧ b ≤ Objects.ArraySearch.limit)
    return (.pair n a b,← close none ts)
  | ts => do
    let (g,tail) ← RegExpUnicodeExec.Parser.goal (some rx) (some (subject,s)) (some result) ts
    match g with
    | .array .nonNull => return (.nonNull,tail)
    | .array (.value k d) => return (.own k d,tail)
    | .offset d => return (.cursor d,tail)
    | _ => none

def more (rx subject result : String) (s : Values.Text) : Nat → Reader (List Goal)
  | k+1,.word "assert" :: ts => do
    let (g,ts) ← goal rx subject result s (.word "assert" :: ts)
    let (gs,tail) ← more rx subject result s k ts
    return (g :: gs,tail)
  | _,ts => some ([],ts)

end JsProof.Test262.RegExpPairEdition.Parser
