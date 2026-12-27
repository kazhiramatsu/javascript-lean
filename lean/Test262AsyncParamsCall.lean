import Test262AsyncParamsForm
import Test262AsyncDelegateRead

/-!
A synchronous throw assertion invokes the generator function without
requesting next. The async observer advances a returned generator once,
or awaits a normal async function through its native then chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams.Read
open Destructuring.Read (take)
open AsyncDelegate (assertAt message numberCheck arrow raiseTest)

def fault : Reader Fault
  | ⟨.word "ReferenceError",_⟩ :: ts => some (.reference,ts)
  | ⟨.word "Test262Error",_⟩ :: ts => some (.test,ts)
  | _ => none

def invoke (f : Site) (ts : Tokens) : Option (List Term × Tokens) := do
  args (← take [.lp] (← take f.path ts))

def throws (f : Site) (ts : Tokens) : Option (List Term × Observation × Nat × Tokens) := do
  guard f.form.generator
  let (e,ts) ← fault (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let ts ← take [.comma,.word "function",.lp,.rp,.lc] ts
  let (inputs,ts) ← invoke f ts
  let (n,tail) ← numberCheck "callCount" (← take [.semi,.rc,.rp,.semi] ts)
  return (inputs,.throws e,n,tail)

def countObserver (fails : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← arrow (← take [.lp,.rp] ts)
  let ts ← assertAt "callCount" (← take [.lc] ts)
  let ⟨.comma,_⟩::⟨.number n,_⟩::tail := ts | none
  let ts := match tail with
    | ⟨.comma,_⟩::⟨.str _,_⟩::more => more
    | more => more
  let ts ← take [.rp] ts
  -- Only a right brace can finish this observer without a semicolon.
  let ts ← take [.rc] ((take [.semi] ts).getD ts)
  let ts ← if fails then take [.comma,.word "$DONE"] ts else some ts
  return (n,← take [.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts)

def observe (f : Site) (ts : Tokens) : Option (List Term × Observation × Nat × Tokens) := do
  let (inputs,ts) ← invoke f ts
  let ts ← if f.form.generator then take [.dot,.word "next",.lp,.rp] ts else some ts
  let ts ← take [.dot,.word "then",.lp] ts
  if let some rest := take [.word "_"] ts then
    guard (!f.form.generator)
    let ts ← raiseTest (← take [.lc] (← arrow rest))
    let ts ← arrow (← take [.rc,.comma,.word "error"] ts)
    let (e,ts) ← fault (← take [.dot,.word "constructor",.comma] (← assertAt "error" ts))
    let (n,tail) ← countObserver true (← take [.rp,.rp,.dot,.word "then",.lp] ts)
    return (inputs,.reject e,n,tail)
  let (n,tail) ← countObserver false ts
  return (inputs,.resolve,n,tail)

def effect (hasRef : Bool) (ts : Tokens) : Option ((Target × Nat) × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (target,ts) ← if let some rest := take [.word "ref",.dot,.word "length"] ts then do
    guard hasRef
    pure (Target.length,rest)
  else do
    let (x,rest) ← identifier ts
    pure (Target.global x,rest)
  let ⟨.comma,_⟩::⟨.number n,_⟩::rest := ts | none
  return ((target,n),← message rest)

def trailing (hasRef : Bool) : Nat → Tokens → Option (List (Target × Nat))
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← effect hasRef ts
    return x::(← trailing hasRef n ts)

def script (ts : Tokens) : Option Program := do
  let (g,ts) ← globals ts
  let (f,ts) ← site ts
  let (arguments,e,n,ts) ← throws f ts <|> observe f ts
  let effects ← trailing f.hasRef ts.length ts
  return ⟨g,f.form,f.signature,arguments,e,n,effects⟩

end JsProof.Test262.AsyncParams.Read
