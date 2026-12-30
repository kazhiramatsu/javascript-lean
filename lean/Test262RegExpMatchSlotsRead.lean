import Test262RegExpMatchSlotsTerms

/-! Require a non-empty sequence using just one of the two helper
interfaces for each Script. Reject any unconsumed suffix. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchSlots
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open TypedArrayBrands (Tokens Reader)

def action (x : Input) (descriptor : Bool) : Reader Action
  | .word "assert"::.dot::.word "compareArray"::.lp::t => do
    guard (!descriptor)
    pair x t
  | .word "assert"::.dot::.word "sameValue"::.lp::t => do
    guard (!descriptor)
    sameValue x t
  | t => do
    guard descriptor
    let ((k,f),rest) ← RegExpResultProbe.assertion x.pairs t
    guard (Key.string k).arrayIndex.isSome
    return (.flags k f,rest)

def actions (x : Input) (descriptor : Bool) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← action x descriptor t
    return a :: (← actions x descriptor n t)

def parse (ts : Lex.Tokens) : Option Program := do
  let (x,t) ← input (ts.map Lex.Token.kind)
  let .word first::_ := t | none
  let rows ← actions x (first == "verifyProperty") t.length t
  return ⟨x,rows⟩

abbrev lexAll := RegExpScan.lexAll


end JsProof.Test262.RegExpMatchSlots
