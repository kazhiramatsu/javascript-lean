import Test262RegExpFlagViewsRun

/-! Closed primitive, data, prototype and Proxy creation forms.
The only supported trap is a zero-formal method returning a Boolean.
The factory accepts plain literal words and string arguments. -/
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
open RegExpInventory (boolean)
open RegExpModifier (Source spelling)

def field (s : Text) : Option Flag := do
  let .field f ← RegExpInventory.target s | none
  return f

def datum : Reader Datum
  | .text s :: ts => some (.text s,ts)
  | .decimal n :: ts => do guard (n ≤ ArraySearch.limit);return (.number (.ofNat n),ts)
  | .word "null" :: ts => some (.null,ts)
  | .word "undefined" :: ts => some (.undef,ts)
  | .word n :: ts => do return (.flag (← boolean n),ts)
  | _ => none

def fields (seen : List Flag) : Nat → Reader Fields
  | _,.rc :: ts => some ([],ts)
  | fuel+1,.word k :: .colon :: ts => do
    let f ← field (Assignments.ascii k)
    guard (!seen.contains f)
    let (d,rest) ← datum ts
    match rest with
    | .rc :: ts => return ([(f,d)],ts)
    | .comma :: ts =>
      let (xs,ts) ← fields (f::seen) fuel ts
      return ((f,d)::xs,ts)
    | _ => none
  | _,_ => none

def proxyBody : Reader Bool
  | .word "return" :: .word b :: .rc :: ts
  | .word "return" :: .word b :: .semi :: .rc :: ts => do return (← boolean b,ts)
  | _ => none

def argument : Reader Arg
  | .rp :: ts => some (.primitive .undef,ts)
  | .lc :: .word "__proto__" :: .colon :: .lc :: ts => do
    let (xs,.rc :: .rp :: ts) ← fields [] 8 ts | none
    return (.parent xs,ts)
  | .lc :: ts => do
    let (xs,.rp :: ts) ← fields [] 8 ts | none
    return (.plain xs,ts)
  | .word "new" :: .word "Proxy" :: .lp :: .lc :: .rc :: .comma :: .lc ::
    .word "get" :: .lp :: .rp :: .lc :: ts => do
    let (b,.rc :: .rp :: .rp :: ts) ← proxyBody ts | none
    return (.proxy b,ts)
  | ts => do
    let (d,.rp :: ts) ← datum ts | none
    return (.primitive d,ts)

def source : Reader Source
  | .word "RegExp" :: .lp :: .text body :: .rp :: ts =>
    some (⟨⟨body,none⟩,true⟩,ts)
  | .word "RegExp" :: .lp :: .text body :: .comma :: .text fs :: .rp :: ts =>
    some (⟨⟨body,some fs⟩,true⟩,ts)
  | .word raw :: ts => do
    let x ← spelling raw
    return (⟨x,false⟩,ts)
  | _ => none

def native (ts : Tokens) : Option (Source × Tokens) := do
  let (s,ts) ← source ts
  guard (admits s)
  return (s,ts)

def fresh (xs : List String) :=
  RegExpInventory.fresh ("Proxy" :: "Function" :: "Test262Error" :: "print" :: "$262" :: xs)

end JsProof.Test262.RegExpFlagViews
