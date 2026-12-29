import Test262NumericHooksRun

/-!
The shared scanner retains line breaks, rejects loose inequality and
represents !== with .bang. The object rebinding, no-LineTerminator
restrictions, thrower expressions, complete catch tests and fallback
diagnostic calls must all be consumed. The grammar has no free user
bindings inside any callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericHooks
open JsProof.Values JsProof.Objects
open ArrayPrimitive (Body Methods Call Memory EventLog objectId initial conversion)
open NumericPrefix (V Invoked)
open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take finish)
open NumericBinding.Read (fail message)

namespace Read
abbrev Parser (A : Type) := Tokens → Option (A × Tokens)
abbrev Terms := List Lexeme

def same : Terms := [.word "assert",.dot,.word "sameValue",.lp]
def caught : Terms := [.rc,.word "catch",.lp,.word "e",.rp,.lc]

def call : Use → Terms
  | .floating => [.word "parseFloat",.lp,.word "object",.rp]
  | .integer => [.word "parseInt",.lp,.word "object",.rp]
  | .radix => [.word "parseInt",.lp,.str [49,49],.comma,.word "object",.rp]

def number : Parser Number
  | ⟨.number n,_⟩::ts => do
    guard (n ≤ 2)
    return (.ofNat n,ts)
  | ⟨.word "NaN",_⟩::ts => some (.nan,ts)
  | _ => none

def expression : Parser Body
  | ⟨.word "return",_⟩::⟨.number n,false⟩::ts => do
    guard (n ≤ 2)
    return (.nat n,ts)
  | ⟨.word "return",_⟩::⟨.lc,false⟩::⟨.rc,_⟩::ts => some (.object,ts)
  | ⟨.word "throw",_⟩::⟨.str s,false⟩::ts => some (.fail s,ts)
  | _ => none

def hook (name : String) (ts : Tokens) : Option (Body × Tokens) := do
  let (v,t) ← expression (← take [.word name,.colon,.word "function",.lp,.rp,.lc] ts)
  return (v,← take [.rc] ((take [.semi] t).getD t))

def methods (ts : Tokens) : Option (Methods × Tokens) := do
  if let some (v,t) := hook "valueOf" ts then
    if let some t := take [.comma] t then
      let (s,t) ← hook "toString" t
      return (⟨some v,some s⟩,t)
    return (⟨some v,none⟩,t)
  let (s,t) ← hook "toString" ts
  return (⟨none,some s⟩,t)

def declare (ts : Tokens) : Option (Methods × Tokens) := do
  let (m,t) ← methods (← take [.word "var",.word "object",.eq,.lc] ts)
  let t ← take [.rc] t
  if let some t := take [.semi] t then return (m,t)
  let ⟨.word _,true⟩::_ := t | none
  return (m,t)

def select (ts : Tokens) : Option (Use × Tokens) := do
  if let some t := take (call .floating) ts then return (.floating,t)
  if let some t := take (call .integer) ts then return (.integer,t)
  return (.radix,← take (call .radix) ts)

def normal (ts : Tokens) : Option ((Use × Claim) × Tokens) := do
  if let some t := take same ts then
    let (k,t) ← select t
    let t ← take [.comma] t
    if k = .radix then
      let (n,t) ← number (← take [.word "parseInt",.lp,.str [49,49],.comma] t)
      return ((k,.pair n),← finish (← take [.rp] t))
    let (n,t) ← number t
    return ((k,.same n),← finish t)
  let (n,t) ← number (← take ([.word "if",.lp] ++ call .floating ++ [.bang]) ts)
  let t ← fail (call .floating) (← take [.rp,.lc] t)
  return ((.floating,.strict n),← take [.rc] t)

def normalCatch (k : Use) (ts : Tokens) : Option Tokens := do
  let t ← take caught ts
  if k = .floating then
    let (_,t) ← message (← take [.word "if",.lp,.word "e",.same] t)
    let t ← fail [] (← take [.rp,.lc] t)
    let t ← fail [.word "e"] (← take [.rc,.word "else",.lc] t)
    return ← take [.rc,.rc] t
  let (_,t) ← message (← take [.word "assert",.dot,.word "notSameValue",.lp,.word "e",.comma] t)
  take [.rc] (← finish t)

def floatError (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take [.word "if",.lp] ts
  let (c,t) ← if let some u := take [.word "e",.bang] t then do
      let (s,u) ← message u
      pure (Claim.thrown s,u)
    else do
      let u ← take [.lp,.word "e",.word "instanceof",.word "TypeError",.rp,.bang,.word "true"] t
      pure (Claim.denied,u)
  let t ← fail [.word "e"] (← take [.rp,.lc] t)
  return (c,← take [.rc,.rc] t)

def intError (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take (same ++ [.word "e"]) ts
  if let some u := take [.comma] t then
    let (s,u) ← message u
    return (.thrown s,← take [.rc] (← finish u))
  let t ← take [.word "instanceof",.word "TypeError",.comma,.word "true"] t
  return (.denied,← take [.rc] (← finish t))

def abrupt (ts : Tokens) : Option ((Use × Claim) × Tokens) := do
  let (k,t) ← select ts
  let t ← take [.semi] t
  let t ← if k = .floating then fail (call k) t else do
    let (_,t) ← message (← take [.word "Test262Error",.dot,.word "thrower",.lp] t)
    take ([.plus,.lp] ++ call k ++ [.rp,.rp,.semi]) t
  let t ← take caught t
  let (claim,t) ← if k = .floating then floatError t else intError t
  return ((k,claim),t)

def trial (ts : Tokens) : Option (Trial × Tokens) := do
  let wrapped := take [.word "try",.lc] ts
  let (m,t) ← declare (wrapped.getD ts)
  if let some ((k,c),t) := normal t then
    let t ← if wrapped.isSome then normalCatch k t else pure t
    return (⟨m,k,c⟩,t)
  guard wrapped.isSome
  let ((k,c),t) ← abrupt t
  return (⟨m,k,c⟩,t)

def rest : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← trial ts
    return q :: (← rest n t)
end Read

def lex := NumericBinding.lex

def parse (ts : Tokens) : Option Program := do
  let _::_ := ts | none
  return ⟨← Read.rest ts.length ts⟩

end JsProof.Test262.NumericHooks
