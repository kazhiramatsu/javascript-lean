import Test262StringNumberSplitPowerSyntax

/-! A single complete Script. The decimal literal is preserved as a
coefficient until RoundMV checks every permitted rounding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNumberSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open StringSplitPower (Power)

abbrev lexAll := StringSplitPowerScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts && StringPatternPair.lines ts)
  let .word "var"::.word self::.gt::.word "new"::.word "Number"::.lp::.decimal c::.rp::.semi::
    .word "Number"::.dot::.word "prototype"::.dot::.word "split"::.gt::.word "String"::
    .dot::.word "prototype"::.dot::.word "split"::.semi::t := ts.map Lex.Token.kind | none
  let .word "var"::.word out::.gt::.word receiver::.dot::.word "split"::.lp::
    .decimal d::.comma::t := t | none
  guard (receiver == self && d < 10)
  let (pow,.rp::.semi::.word "var"::.word want::.gt::.lb::t) ← limit t | none
  let names : Names := ⟨self,out,want⟩
  guard names.valid
  let (xs,.semi::t) ← StringSplit.Parser.strings (t.length+1) t | none
  let inspect ← indexed names xs.length (← assertions names t)
  return ⟨⟨false,c,0⟩,d,pow,xs,inspect⟩

end JsProof.Test262.StringNumberSplitPower
