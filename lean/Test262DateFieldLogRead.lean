import Test262DateFieldLogRun
import Test262DateFieldStopRead

/-! A single initially empty string and literal toString functions.
Names are distinct. Repeated arguments reference existing bindings.
The returned number must be on the same line as return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFieldLog
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (text endAssert)
open ArrayLengthRestore (same)
open DateFieldStop (binding object call)

abbrev lexAll := DateFieldStop.lexAll

def declaration (name : String) (ts : Tokens) : Option (Binding × Tokens) := do
  let (x,t) ← object ts
  guard (x != name)
  let (s,t) ← text (← take [.word name,.addEq] t)
  let ⟨.number n,false⟩::t ← take [.semi,.word "return"] t | none
  guard (n < 65536)
  return (⟨x,s,n⟩,← take [.semi,.rc,.rc,.semi] t)

def declarations (name : String) : Nat → Reader (List Binding)
  | n+1,⟨.word "var",line⟩::t => do
    let (b,t) ← declaration name (⟨.word "var",line⟩::t)
    let (bs,t) ← declarations name n t
    guard (bs.all fun a => a.name != b.name)
    return (b::bs,t)
  | _,t => some ([],t)

def arguments : Nat → Reader (List String)
  | 0,_ => none
  | k+1,ts => do
    let (x,t) ← word ts
    match t with
    | ⟨.rp,_⟩::u => return ([x],u)
    | ⟨.comma,_⟩::u =>
      let (xs,t) ← arguments k u
      return (x::xs,t)
    | _ => none

def parse (ts : Tokens) : Option Program := do
  let (name,t) ← binding ts
  let ⟨.str [],_⟩::⟨.semi,_⟩::t := t | none
  let (bs,t) ← declarations name 10 t
  let (ctor,t) ← call t
  let (xs,t) ← arguments 7 t
  guard (xs.all fun x => bs.any fun b => b.name == x)
  let t ← same (← take [.semi] t)
  let (s,t) ← text (← take [.word name,.comma] t)
  let [] ← endAssert t | none
  let p : Program := ⟨bs,ctor,xs,s⟩
  guard (scope p)
  return p

end JsProof.Test262.DateFieldLog
