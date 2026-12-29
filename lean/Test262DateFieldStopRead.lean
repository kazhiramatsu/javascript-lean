import Test262DateFieldStopRun
import Test262DatePoisonRead

/-!
Read both object literals and the initialized counter, then consume
every throw assertion and optional counter check. The two bindings
cannot alias or shadow any named intrinsic or captured counter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFieldStop
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName endAssert)
open ArrayLengthRestore (natural same)
open DatePoison (firstNumbers)

abbrev lexAll := DatePoison.lexAll

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← localName (← take [.word "var"] ts)
  guard (x != "Test262Error" && x != "TypeError" && x != "Date")
  return (x,← take [.eq] t)

def object (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← binding ts
  return (x,← take [.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc] t)

def declarations (ts : Tokens) : Option (String × String × String × Tokens) := do
  let (bad,t) ← object ts
  let ⟨.word "new",false⟩::t ← take [.word "throw"] t | none
  let (later,t) ← object (← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi] t)
  let (name,t) ← word t
  let (count,t) ← binding (← take [.addEq,.number 1,.semi,.rc,.rc,.semi] t)
  guard (name == count && bad != later && count != bad && count != later)
  return (bad,later,count,← take [.number 0,.semi] t)

def call (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.word "new",.word "Date",.lp] ts then return (true,t)
  else return (false,← take [.word "Date",.dot,.word "UTC",.lp] ts)

def countRead (count : String) (ts : Tokens) : Option (Option Nat × Tokens) := do
  if let some t := same ts then
    let (n,t) ← natural (← take [.word count,.comma] t)
    return (some n,← endAssert t)
  else return (none,ts)

def row (bad later count : String) (ts : Tokens) : Option (Row × Tokens) := do
  let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  guard (err == "Test262Error" || err == "TypeError")
  let (ctor,t) ← call (← take [.comma,.word "function",.lp,.rp,.lc] t)
  let (ns,t) ← firstNumbers 6 t
  let t ← take [.word bad] t
  let (has,t) := match take [.comma,.word later] t with
    | some u => (true,u)
    | none => (false,t)
  let t ← endAssert (← take [.rp,.semi,.rc] t)
  let (n,t) ← countRead count t
  let r : Row := ⟨ctor,ns,has,err == "Test262Error",n⟩
  guard (scope r)
  return (r,t)

def rows (bad later count : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← row bad later count t
    return r::(← rows bad later count n t)

def parse (ts : Tokens) : Option Program := do
  let (bad,later,count,t) ← declarations ts
  let p ← rows bad later count 16 t
  guard (!p.isEmpty)
  return p

end JsProof.Test262.DateFieldStop
