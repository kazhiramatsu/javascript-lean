import Test262ArrayConfigGuardRun

/-! Dense unsigned literals and one or more pure descriptor attempts.
The callback is an arrow with no line terminator before the arrow token. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConfigGuard
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (Reader take)
open EnumerateOwnFlag (localName endAssert)
open ArrayLengthRestore (natural itemsAfter)

abbrev lexAll := ProtoRealm.lexAll

def optional : Reader (Option Nat)
  | ⟨.word "value",_⟩::⟨.colon,_⟩::t => do
    let (n,t) ← natural t
    return (some n,← take [.comma] t)
  | t => some (none,t)

def attempt (x : String) (ts : Tokens) : Option ((Option Nat × Bool) × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let ⟨.arrow,false⟩::t := t | none
  let t ← take [.lc,.word "Object",.dot,.word "defineProperty",.lp,.word x,.comma,
    .str (Assignments.ascii "length"),.comma,.lc] t
  let (value,t) ← optional t
  let ⟨.word flag,_⟩::t ← take [.word "configurable",.colon] t | none
  guard (flag == "true" || flag == "false")
  let t ← endAssert (← take [.rc,.rp,.semi,.rc] t)
  return ((value,flag == "true"),t)

def series (x : String) : Nat → Tokens → Option (List (Option Nat × Bool))
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← attempt x t
    if t.isEmpty then return [a]
    return a :: (← series x n t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "let"] ts)
  let (ns,t) ← itemsAfter 16 (← take [.eq,.lb] t)
  return ⟨ns,← series x 12 (← take [.semi] t)⟩

end JsProof.Test262.ArrayConfigGuard
