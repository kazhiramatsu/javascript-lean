import Test262DateObjectIdentityRun
import Test262ArrayLengthRestoreRead

/-! A single two-component Date constructor and a direct Object
constructor. All arguments are evaluated from small numeric literals
or the two distinct local bindings. The method calls are on the alias. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DateObjectIdentity
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take)
open EnumerateOwnFlag (localName endAssert)
open ArrayLengthRestore (natural same)

abbrev lexAll := ProtoRealm.lexAll

def readMethod (x : String) (m : Objects.Dates.Method) (ts : Tokens) :
    Option (Nat × Tokens) := do
  let (n,t) ← natural (← take [.word x,.dot,.word m.name,.lp,.rp,.comma] (← same ts))
  return (n,← endAssert t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "var"] ts)
  let (y,t) ← natural (← take [.eq,.word "new",.word "Date",.lp] t)
  let (m,t) ← natural (← take [.comma] t)
  let (alias,t) ← localName (← take [.rp,.semi,.word "var"] t)
  guard (x != alias)
  let t ← take [.eq,.word "new",.word "Object",.lp,.word x,.rp,.semi] t
  let t ← endAssert (← take [.word alias,.comma,.word x] (← same t))
  let (year,t) ← readMethod alias yearly t
  let (month,[]) ← readMethod alias monthly t | none
  return ⟨y,m,year,month⟩

end JsProof.Test262.DateObjectIdentity
