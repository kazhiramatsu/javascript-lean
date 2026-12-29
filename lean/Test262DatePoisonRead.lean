import Test262DatePoisonRows
import Test262DateAppearanceRead

/-!
The constructor binds one parameter. valueOf throws a newly allocated
Test262Error, with no line terminator following throw. Read one dense
numeric prefix followed by one or more fresh poison constructors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DatePoison
open Objects Objects.Dates
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader word)
open ArrayLengthRestore (natural)
open EnumerateOwnFlag (localName endAssert)

abbrev lexAll := DateAppearance.lexAll

def declaration (ts : Tokens) : Option (String × Tokens) := do
  let (name,t) ← localName (← take [.word "function"] ts)
  let (v,t) ← localName (← take [.lp] t)
  guard (v != name && name != "Test262Error" && v != "Test262Error" &&
    name != "Date" && name != "TypeError")
  let ⟨.word "new",false⟩::t ← take [.rp,.lc,.word "this",.dot,.word "value",.eq,.word v,.semi,
    .word "this",.dot,.word "valueOf",.eq,.word "function",.lp,.rp,.lc,.word "throw"] t | none
  return (name,← take [.word "Test262Error",.lp,.rp,.semi,.rc,.semi,.word "this",.dot,
    .word "toString",.eq,.word "function",.lp,.rp,.lc,.rc,.semi,.rc] t)

def firstNumbers : Nat → Reader (List Epoch)
  | 0,t => some ([],t)
  | n+1,t => do
    if let some (v,t) := natural t then
      let (xs,u) ← firstNumbers n (← take [.comma] t)
      return (.finite v::xs,u)
    else return ([],t)

def next (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (v,t) ← natural (← take [.word "new",.word name,.lp] ts)
  return (v,← take [.rp] t)

def following (name : String) : Nat → Reader (List Nat)
  | _,⟨.rp,_⟩::t => some ([],t)
  | n+1,⟨.comma,_⟩::ts => do
    let (v,t) ← next name ts
    let (xs,t) ← following name n t
    return (v::xs,t)
  | _,_ => none

def row (name : String) (ts : Tokens) : Option (Row × Tokens) := do
  let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  guard (err == "Test262Error" || err == "TypeError")
  let ⟨.arrow,false⟩::t ← take [.comma,.lp,.rp] t | none
  let (ns,t) ← firstNumbers 6 (← take [.lc,.word "new",.word "Date",.lp] t)
  let (x,t) ← next name t
  let (ys,t) ← following name (6-ns.length) t
  return (⟨ns,x,ys,err == "Test262Error"⟩,← endAssert (← take [.semi,.rc] t))

def rows (name : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← row name t
    return r::(← rows name n t)

def parse (ts : Tokens) : Option Program := do
  let (name,t) ← declaration ts
  let p ← rows name 16 t
  guard (!p.isEmpty)
  return p

end JsProof.Test262.DatePoison
