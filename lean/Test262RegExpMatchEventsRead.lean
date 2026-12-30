import Test262RegExpMatchEventsTerms

/-! Parse the complete Script with a single declaration of the answer
and checked assignments in all following rounds. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

abbrev lexAll := RegExpSymbolSplitScan.lexAll

def remaining (p : Header) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,xs => do
    let (inputs,xs) ← data p xs
    let (answer,xs) ← callSite p xs
    guard (p.names.answer = answer)
    let (record,ts) ← observation p xs
    return ⟨inputs,record⟩ :: (← remaining p k ts)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (h,xs) ← header (ts.map Lex.Token.kind)
  let (inputs,.word "var"::xs) ← data h xs | none
  let (answer,xs) ← callSite h xs
  let core := {h.core with names := {h.names with answer}}
  let p := {h with core}
  guard (RegExpCartesian.distinct ["null"] (p.names.factory::p.names.reset::p.vars))
  let (record,xs) ← observation p xs
  return ⟨p,⟨inputs,record⟩ :: (← remaining p 7 xs)⟩

end JsProof.Test262.RegExpMatchEvents
