import Test262RegExpFlagEntriesLoop

/-! Hoisting is limited to the three distinct helpers. Every call
must match one of the first two names and be consumed in full. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagEntries
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpFlags (Flag)
open RegExpInventory (Target extract Extracted extracted)
open StringFlags (prototype reading)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype callId)
open PrimitiveHome (key)
open RegExpFlagViews (create Created created initial native argument Arg build proxyName callVia
  typeError fresh)
open RegExpModifier (Source)
abbrev lexAll := RegExpFlagEntriesScan.lexAll

def values : Nat → Reader (List Bool)
  | _,.rb :: ts => some ([],ts)
  | _,.word b :: .rb :: ts => do return ([← RegExpInventory.boolean b],ts)
  | fuel+1,.word b :: .comma :: ts => do
    let (xs,ts) ← values fuel ts
    return ((← RegExpInventory.boolean b) :: xs,ts)
  | _,_ => none

def calls (positive negative : String) : Nat → Tokens → Option (List Call)
  | _,[] => some []
  | fuel+1,.word f :: .lp :: ts => do
    if f = positive then
      let (s,.comma :: .lb :: ts) ← native ts | none
      let (xs,.rp :: .semi :: ts) ← values 24 ts | none
      return .native s xs :: (← calls positive negative fuel ts)
    else if f = negative then
      let (a,.semi :: ts) ← argument ts | none
      return .rejects a :: (← calls positive negative fuel ts)
    else none
  | _,_ => none

def notFunction : Lex.Kind → Bool
  | .word "function" => false
  | _ => true

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var" :: .word n :: .gt :: .lb :: ts := ts.map Lex.Token.kind | none
  guard (fresh [] n)
  let (xs,.semi :: ts) ← RegExpInventory.entries 24 ts | none
  let fs ← fieldsOnly xs
  guard (!fs.isEmpty)
  let (name,ts) ← initialLoop n ts
  let (check,tail) ← indexed n (ts.dropWhile notFunction)
  let ((fail,borrow),tail) ← borrowedLoop n tail
  guard (fresh [n,name] check && fresh [n,name,check] fail &&
    fresh [n,name,check,fail] borrow && helper borrow tail)
  let cs ← calls check fail 48 (ts.takeWhile notFunction)
  guard (!cs.isEmpty)
  return ⟨fs,cs⟩

end JsProof.Test262.RegExpFlagEntries
