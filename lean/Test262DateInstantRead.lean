import Test262DateInstantRun
import Test262DateInstantLex
import Test262ProtoRealmSyntax

/-! A complete sequence of epoch assertions, or one bound Date and
a range assertion. Scientific Number inputs and expected BigInts
have disjoint token types. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateInstant
open TemporalLex (Tokens Reader take word endTest)
open DateInstantProperty (method)

def millis : Reader Objects.Dates.Input
  | ⟨.js (.word "NaN"),_⟩::t => some (.invalid,t)
  | ⟨.js (.number n),_⟩::t => some (.millis (Int.ofNat n),t)
  | ⟨.js .minus,_⟩::⟨.js (.number n),_⟩::t => some (.millis (-(Int.ofNat n)),t)
  | _ => none

def nanos : Reader Int
  | ⟨.big n,_⟩::t => some (Int.ofNat n,t)
  | ⟨.js .minus,_⟩::⟨.big n,_⟩::t => some (-(Int.ofNat n),t)
  | _ => none

def newDate : Reader Objects.Dates.Input := fun ts => do
  let (d,t) ← millis (← take [.word "new",.word "Date",.lp] ts)
  return (d,← take [.rp] t)

def rows : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← newDate (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
    let (expected,t) ← nanos (← take [.dot,.word method.key,.lp,.rp,.dot,
      .word "epochNanoseconds",.comma] t)
    return ⟨x,expected⟩::(← rows n (← endTest t))

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "var"] ts then
    let (x,t) ← word t
    guard (Realm.scriptIdentifier x && (ProtoRealm.Intrinsic.global x).isNone &&
      !["Date","assert","NaN","TypeError","RangeError"].contains x)
    let (d,t) ← newDate (← take [.eq] t)
    let (err,t) ← word (← take [.semi,.word "assert",.dot,.word "throws",.lp] t)
    guard (err == "RangeError" || err == "TypeError")
    let t ← take [.comma,.word "function",.lp,.rp,.lc,.word x,.dot,.word method.key,
      .lp,.rp,.semi,.rc] t
    let [] ← endTest t | none
    return .error d (err == "RangeError")
  let out ← rows ts.length ts
  guard (!out.isEmpty)
  return .values out

end JsProof.Test262.DateInstant
