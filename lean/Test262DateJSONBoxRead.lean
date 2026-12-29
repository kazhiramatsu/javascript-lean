import Test262DateJSONBoxRun
import Test262DateJSONAbruptRead
import Test262DateHintRejectRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONBox
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (text endAssert)
open ArrayLengthRestore (same natural)
open DateJSONAbrupt (introduction method)
open DateHintReject (datum)

abbrev lexAll := DateAppearance.lexAll

def nonfinite : Reader Nonfinite
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.word "Infinity",_⟩::t => some (.infinity false,t)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.infinity true,t)
  | _ => none

def unrestricted : Tokens → Bool
  | ⟨_,false⟩::_ => true
  | _ => false

def returning (t : Tokens) : Option Tokens := do
  let t ← take [.word "return"] t
  guard (unrestricted t)
  return t

def throwing (t : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::t ← take [.word "throw"] t | none
  take [.word "Test262Error",.lp,.rp,.semi,.rc] t

def site : Reader Site
  | ⟨.word "this",_⟩::t => some (.global,t)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word "prototype",_⟩::t => some (.number,t)
  | ⟨.word "Symbol",_⟩::⟨.dot,_⟩::⟨.word "prototype",_⟩::t => some (.symbol,t)
  | _ => none

def assign (t : Tokens) := take [.dot,.word "toISOString",.eq,.word "function",.lp,.rp,.lc] t

def update : Reader Line := fun ts => do
  let (atSite,t) ← site ts
  let (v,t) ← datum (← returning (← assign t))
  return (.update atSite v,← take [.semi,.rc,.semi] t)

def called (f : String) (t : Tokens) := take [.word f,.dot,.word "call",.lp] t

def missing : Reader Input
  | ⟨.word "undefined",_⟩::t => some (.nil false,t)
  | ⟨.word "null",_⟩::t => some (.nil true,t)
  | _ => none

def nilCheck (f : String) : Reader Line := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (v,t) ← missing (← called f t)
  return (.probe v .caught,← endAssert (← take [.rp,.semi,.rc] t))

def inlineArg : Reader Input := fun ts => do
  if let some t := take [.word "Symbol",.lp,.rp] ts then return (.token,t)
  if let some (n,t) := natural ts then return (.finite n,t)
  let t ← throwing (← take [.lc,.word "get",.word "toISOString",.lp,.rp,.lc] ts)
  let t ← take [.comma,.word "valueOf",.colon,.word "function",.lp,.rp,.lc] t
  let (n,t) ← nonfinite (← returning t)
  let t ← take [.semi,.rc] t
  return (.accessor n,← take [.rc] ((take [.comma] t).getD t))

def result (r : Input) : Reader Line := fun ts => do
  let (x,t) ← datum (← take [.rp,.comma] ts)
  return (.probe r (.normal x),← endAssert t)

def compare (f : String) : Reader Line := fun ts => do
  let (input,t) ← inlineArg (← called f (← same ts))
  result input t

def numberObject (f : String) : Reader (String × Line) := fun ts => do
  let (x,t) ← introduction ts
  let (n,t) ← nonfinite (← take [.word "new",.word "Number",.lp] t)
  let t ← throwing (← assign (← take [.rp,.semi,.word x] t))
  let t ← called f (← same (← take [.semi] t))
  let (step,t) ← result (.numberObject n) (← take [.word x] t)
  return ((x,step),t)

def rows (f : String) : Nat → List String → Bool → Tokens → Option (List Line)
  | _,_,_,[] => some []
  | 0,_,_,_ => none
  | n+1,names,used,ts => do
    if let some ((x,l),t) := numberObject f ts then
      guard (!names.contains x)
      return l::(← rows f n (x::names) used t)
    let (l,t) ← update ts <|> nilCheck f ts <|> compare f ts
    let once := match l with
      | .probe .token _ => true
      | _ => false
    guard (!(used && once))
    return l::(← rows f n names (used || once) t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← introduction ts
  let steps ← rows x 16 [x] false (← take (method ++ [.semi]) t)
  guard (steps.any fun l => match l with
    | .probe .. => true
    | _ => false)
  return ⟨steps⟩

end JsProof.Test262.DateJSONBox
