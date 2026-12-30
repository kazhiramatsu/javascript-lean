import Test262RegExpArityRun

/-! Direct RegExp.length or inherited constructor.length, with
unambiguous receivers and a safe natural literal for comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpArity
open Objects
open TypedArrayBrands (Tokens Reader)
open RegExpModifier (Source)
open RegExpFlagViews (create Created created native)
open RegExpIterator (globalId)
open StringMatchIterator (ctor)
open StringFlags (prototype)
open StringScripts (World State)
open PrimitiveHome (key)
abbrev lexAll := RegExpArrowScan.lexAll

def length : Reader (Option Source)
  | .word "RegExp" :: .dot :: .word "length" :: ts => some (none,ts)
  | ts => do
    let (s,.dot :: .word "constructor" :: .dot :: .word "length" :: ts) ← native ts | none
    return (some s,ts)

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | fuel+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (s,.comma :: .decimal k :: .rp :: .semi :: tail) ← length ts | none
    guard (k ≤ ArraySearch.limit)
    return ⟨s,k⟩ :: (← rows fuel tail)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts && !ts.isEmpty)
  rows 48 (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpArity
