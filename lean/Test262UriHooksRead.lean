import Test262UriHooksRun

/-!
The URI call and the diagnostic arm must name the same binding. Callback returns and throws respect the line restriction. Catch tests only inspect the thrown text or TypeError brand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHooks
open JsProof.Values JsProof.Objects
open UriBinding (Native)
open GeneratorMeta (V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take)
open NumericBinding.Read (message fail Parser Terms)
open UriBinding.Read (named)

namespace Read

def expression : Parser Body
  | ⟨.word "return",_⟩::⟨.str s,false⟩::ts => some (.text s,ts)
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


def call (k : Native) : Terms := [.word k.name,.lp,.word "object",.rp]

def normal (ts : Tokens) : Option (Native × Claim × Tokens) := do
  let (k,ts) ← named (← take [.word "if",.lp] ts)
  let (expected,ts) ← message (← take [.lp,.word "object",.rp,.bang] ts)
  let ts ← fail (call k) (← take [.rp,.lc] ts)
  return (k,.normal expected,← take [.rc] ts)

def caught : Terms := [.rc,.word "catch",.lp,.word "e",.rp,.lc]

def normalCatch (ts : Tokens) : Option Tokens := do
  let t ← take caught ts
  let (_,t) ← message (← take [.word "if",.lp,.word "e",.same] t)
  let t ← fail [] (← take [.rp,.lc] t)
  let t ← fail [.word "e"] (← take [.rc,.word "else",.lc] t)
  take [.rc,.rc] t

def abrupt (ts : Tokens) : Option (Native × Claim × Tokens) := do
  let (k,ts) ← named ts
  let ts ← fail (call k) (← take [.lp,.word "object",.rp,.semi] ts)
  let t ← take [.word "if",.lp] (← take caught ts)
  let (c,t) ← if let some u := take [.word "e",.bang] t then do
      let (s,u) ← message u
      pure (Claim.thrown s,u)
    else do
      let u ← take [.lp,.word "e",.word "instanceof",.word "TypeError",.rp,.bang,.word "true"] t
      pure (Claim.denied,u)
  let t ← fail [.word "e"] (← take [.rp,.lc] t)
  return (k,c,← take [.rc,.rc] t)

def trial (ts : Tokens) : Option (Trial × Tokens) := do
  if let some ts := take [.word "try",.lc] ts then
    let (m,ts) ← declare ts
    if let some (k,c,ts) := normal ts then
      return (⟨m,k,c⟩,← normalCatch ts)
    let (k,c,ts) ← abrupt ts
    return (⟨m,k,c⟩,ts)
  let (m,ts) ← declare ts
  let (k,c,ts) ← normal ts
  return (⟨m,k,c⟩,ts)

def sequence : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (q,ts) ← trial ts
    return q :: (← sequence n ts)

end Read

def lex := NumericBinding.lex

def parse (ts : Tokens) : Option Program := do
  let trials ← Read.sequence (ts.length+1) ts
  guard (!trials.isEmpty)
  return ⟨trials⟩

end JsProof.Test262.UriHooks
