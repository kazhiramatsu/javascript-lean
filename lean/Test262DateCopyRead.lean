import Test262DateCopyRun
import Test262DateUtcRead

/-!
A single numeric binding, a fresh Date, two method assignments and a
distinct Date copy. Constructor and harness bindings cannot be shadowed.
The restricted throw line and literal messages are checked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateCopy
open JsProof.Test262.Runtime (Tokens)
open EnumerateOwnFlag (localName text endAssert)
open ProtoRealm.Read (take word)

abbrev lexAll := DateUtc.lexAll

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (kind,t) ← word ts
  guard (kind == "var" || kind == "const")
  let (x,t) ← localName t
  guard (x != "Date" && x != "Test262Error" && x != "NaN" && x != "Infinity")
  return (x,← take [.eq] t)

def assign (x method : String) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let ⟨.word "new",false⟩::t ← take [.word x,.dot,.word method,.eq,.word "function",
    .lp,.rp,.lc,.word "throw"] ts | none
  let (s,t) ← text (← take [.word "Test262Error",.lp] t)
  return (s,← take [.rp,.semi,.rc,.semi] t)

def allocation (x : String) (ts : Tokens) : Option (String × Tokens) := do
  let (y,t) ← binding ts
  guard (y != x)
  return (y,← take [.word "new",.word "Date",.lp,.word x,.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← binding ts
  let (a,t) ← DateUtc.numeric t
  let (i,t) ← allocation n (← take [.semi] t)
  let (first,t) ← assign i "toString" t
  let (second,t) ← assign i "valueOf" t
  let (j,t) ← allocation i t
  guard (j != n)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word j,.dot,.word "getTime",
    .lp,.rp,.comma] t
  let (want,t) ← match take [.word n] t with
    | some u => some (a,u)
    | none => DateUtc.numeric t
  let [] ← endAssert t | none
  return ⟨a,first,second,want⟩

end JsProof.Test262.DateCopy
