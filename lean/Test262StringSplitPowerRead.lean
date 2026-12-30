import Test262StringSplitPowerScan
import Test262StringSplitPowerSyntax

/-! Bind every receiver, assignment and assertion to the same two
distinct variable declarations, with no shadowing of harness globals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open TypedArrayBrands (Tokens)
open StringPattern.Parser (safe restricted)

abbrev lexAll := StringSplitPowerScan.lexAll

def more (input out : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,u) ← row input out t
    return r :: (← more input out n u)

def valid (x : String) := safe x && x != "Array"

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let .word "var"::.word input::.gt::.text s::.semi::.word "var"::.word out::t :=
    ts.map Lex.Token.kind | none
  guard (valid input && valid out && input != out)
  let (r,u) ← row input out (.word out::t)
  return ⟨s,r :: (← more input out u.length u)⟩

end JsProof.Test262.StringSplitPower
