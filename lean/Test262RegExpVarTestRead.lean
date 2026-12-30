import Test262RegExpVarTestRun

/-! A separate var statement, plain assignment and full test
assertion. A lookahead cannot smuggle in a capture or a quantifier. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpVarTest
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open RegExpMatch (Lookup)
open RegExpBirth (Binding Frame declare Declared declared create Created created lookup)
open RegExpModifier (initial)
open RegExpContext (invoke Invoked invoked)
open Objects.RegExpContext (Rule)
open RegExpCore (AnswerId)
open StringScripts (World)
abbrev lexAll := RegExpArrowScan.lexAll

def polarity : Text → Option Bool
  | [40,63,61,41] => some true
  | [40,63,33,41] => some false
  | _ => none

def boolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let [.word "var",.word name,.semi,.word assigned,.gt,.word raw,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word receiver,.dot,.word "test",
    .lp,.text s,.rp,.comma,.word expected,.rp,.semi] := ts.map Lex.Token.kind | none
  guard (RegExpLiveCursor.safe ["NaN","Infinity","globalThis"] name &&
    assigned == name && receiver == name)
  let input ← RegExpModifier.spelling raw
  guard (RegExpModifier.compile input).isSome
  return ⟨⟨name,⟨input,false⟩⟩,← polarity input.pattern,s,← boolean expected⟩

end JsProof.Test262.RegExpVarTest
