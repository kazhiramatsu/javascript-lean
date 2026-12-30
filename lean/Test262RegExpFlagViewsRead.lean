import Test262RegExpFlagViewsTerms

/-! A single hoisted helper, bound to the accessor lookup in its
entirety. The fresh formal can only be forwarded as call's thisArg. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagViews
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
abbrev lexAll := RegExpArrowScan.lexAll

def findHelper : Tokens → Option String
  | .word "function" :: .word f :: _ => some f
  | _ :: ts => findHelper ts
  | [] => none

def helper (name : String) : Tokens → Bool
  | [.word "function",.word f,.lp,.word x,.rp,.lc,.word "return",.word "Object",.dot,
     .word "getOwnPropertyDescriptor",.lp,.word "RegExp",.dot,.word "prototype",.comma,
     .text k,.rp,.dot,.word "get",.dot,.word "call",.lp,.word y,.rp,.semi,.rc] =>
    f == name && fresh [] f && fresh [f] x && x == y &&
      decide (Key.string k = Strings.Protocol.flags)
  | _ => false

def direct (ts : Tokens) : Option (View × Tokens) := do
  let (s,.dot :: .word "flags" :: tail) ← native ts | none
  return (.native s,tail)

def viewOf (f : String) : Reader View
  | .word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word "flags" :: ts =>
    some (.prototype,ts)
  | .word g :: .lp :: ts => do
    if g = f then
      let (v,tail) ← argument ts
      return (.generic v,tail)
    else direct (.word g :: .lp :: ts)
  | ts => direct ts

def statements (f : String) : Nat → Tokens → Option Program
  | fuel+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (v,.comma :: .text s :: .rp :: .semi :: ts) ← viewOf f ts | none
    return ⟨v,some s⟩ :: (← statements f fuel ts)
  | fuel+1,.word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
    .comma :: .lp :: .rp :: .word "=>" :: ts => do
    let (v,.rp :: .semi :: ts) ← viewOf f ts | none
    return ⟨v,none⟩ :: (← statements f fuel ts)
  | _,ts => if helper f ts then some [] else none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ks := ts.map Lex.Token.kind
  let f ← findHelper ks
  let p ← statements f 48 ks
  guard (!p.isEmpty)
  return p

end JsProof.Test262.RegExpFlagViews
