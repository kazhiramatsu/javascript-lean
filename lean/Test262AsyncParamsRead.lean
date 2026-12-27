import Test262AsyncParamsSyntax

/-!
The reader never interprets an unknown expression as an omitted argument.
A trailing comma is punctuation. The only absent arguments are those
beyond the end of the actual argument list.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncParams.Read
open Destructuring.Read (variableName take)

def available (x : String) : Bool :=
  variableName x && !["f","g","ref","error","callCount","__obj"].contains x

def identifier : Reader String
  | ⟨.word x,_⟩::ts => if available x then some (x,ts) else none
  | _ => none

def globals : Tokens → Option (Globals × Tokens)
  | ⟨.word "var",_⟩::⟨.word "callCount",_⟩::⟨.eq,_⟩::⟨.number 0,_⟩::⟨.semi,_⟩::ts =>
    some ([],ts)
  | ⟨.word "var",_⟩::⟨.word x,_⟩::⟨.eq,_⟩::⟨.number 0,_⟩::⟨.semi,_⟩::ts => do
    guard (available x)
    let (g,tail) ← globals ts
    guard ((globalAt g x).isNone)
    return ((x,.counter)::g,tail)
  | ⟨.word "var",_⟩::⟨.word x,_⟩::⟨.eq,_⟩::⟨.lc,_⟩::⟨.rc,_⟩::⟨.semi,_⟩::ts => do
    guard (x = "obj")
    let (g,tail) ← globals ts
    guard ((globalAt g x).isNone)
    return ((x,.object)::g,tail)
  | _ => none

def term : Reader Term
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "void",_⟩::⟨.number 0,_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.word "NaN",_⟩::ts => some (.nan,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.number n,_⟩::ts => some (.num n,ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ts => do
    let (x,rest) ← identifier ts
    return (.read x,rest)

def throwing (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::ts ← take [.lp,.word "function",.lp,.rp,.lc,.word "throw"] ts | none
  take [.word "Test262Error",.lp,.rp,.semi,.rc,.lp,.rp,.rp] ts

def fallback (ts : Tokens) : Option (Default × Tokens) := do
  if let some more := throwing ts then return (.throwing,more)
  if let ⟨.word x,_⟩::⟨.addEq,_⟩::⟨.number 1,_⟩::more := ts then
    guard (available x)
    return (.increment x,more)
  let (value,more) ← term ts
  return (.term value,more)

def param (ts : Tokens) : Option (Param × Tokens) := do
  let (x,ts) ← identifier ts
  if let ⟨.eq,_⟩::more := ts then
    let (d,rest) ← fallback more
    return (⟨x,some d⟩,rest)
  return (⟨x,none⟩,ts)

def series {α : Type} (parse : Reader α) : Nat → Tokens → Option (List α × Tokens)
  | _,⟨.rp,_⟩::ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (x,tail) ← parse ts
    match tail with
    | ⟨.rp,_⟩::rest => return ([x],rest)
    | ⟨.comma,_⟩::rest =>
      let (more,rest) ← series parse n rest
      return (x::more,rest)
    | _ => none

def args (ts : Tokens) := series term ts.length ts

def checks : Nat → Tokens → Option (List Check × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some rest := take [.word "callCount",.eq,.word "callCount",.plus,.number 1,.semi,.rc] ts
      then return ([],rest)
    let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
    let (x,ts) ← identifier ts
    let (expected,ts) ← term (← take [.comma] ts)
    let (more,ts) ← checks n (← AsyncDelegate.message ts)
    return (⟨x,expected⟩::more,ts)

def signature (arrow : Bool) (ts : Tokens) : Option (Definition × Tokens) := do
  let (ps,ts) ← series param ts.length (← take [.lp] ts)
  let ts ← if arrow then AsyncDelegate.arrow ts else some ts
  let (body,ts) ← checks ts.length (← take [.lc] ts)
  return (⟨ps,body⟩,ts)

end JsProof.Test262.AsyncParams.Read
