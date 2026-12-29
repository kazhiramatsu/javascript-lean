import Test262ObjectPreventGrowthRun

/-! An ordinary descriptor is declared locally in the callback, or
at script level for Reflect. The same object and string key must be
used for the final ownership assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectPreventGrowth
open Values Objects
open JsProof.Test262.Runtime (Tokens)
open EnumerateOwnFlag (localName text endAssert)
open ProtoRealm.Read (Reader take)
open ArrayLengthRestore (same natural)

abbrev lexAll := ProtoRealm.lexAll

def attempt (x : String) (ts : Tokens) : Option (Objects.Properties.Method × Text × Nat × Tokens) := do
  let (isObject,t) := match take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.word "function",.lp,.rp,.lc] ts with
    | some t => (true,t)
    | none => (false,ts)
  let (a,t) ← localName (← take [.word "var"] t)
  guard (a != x && a != "arguments" && a != "Reflect")
  let (n,t) ← natural (← take [.eq,.lc,.word "value",.colon] t)
  let t ← take [.rc,.semi] t
  let t ← if isObject then take [.word "Object"] t else take [.word "Reflect"] (← same t)
  let (k,t) ← text (← take [.dot,.word "defineProperty",.lp,.word x,.comma] t)
  let t ← take [.comma,.word a,.rp] t
  if isObject then
    return (.object,k,n,← endAssert (← take [.semi,.rc] t))
  return (.reflect,k,n,← endAssert (← take [.comma,.word "false"] t))

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "var"] ts)
  guard (x != "arguments" && x != "Reflect")
  let (m,k,n,t) ← attempt x (← take [.eq,.lc,.rc,.semi,.word "Object",.dot,
    .word "preventExtensions",.lp,.word x,.rp,.semi] t)
  let ⟨.word b,_⟩::t ← take [.word x,.dot,.word "hasOwnProperty",.lp,.str k,.rp,.comma]
    (← same t) | none
  guard (b == "true" || b == "false")
  let [] ← endAssert t | none
  return ⟨m,k,n,b == "true"⟩

end JsProof.Test262.ObjectPreventGrowth
