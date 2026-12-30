import Test262ErmAbruptPlan

/-!
A missing semicolon is admitted after a declaration or immediately before the enclosing right brace. Restricted newlines after await, using, async, return and throw are checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAbrupt
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (nat takeName message member)
open ErmClosed.Decode (asyncHead harness)
open ErmFailure.Decode (makeError literalEnd)

def binding (k : Family) (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← match k,ts with
    | .async,⟨.word "await",_⟩::⟨.word "using",false⟩::t => some t
    | .sync,⟨.word "using",_⟩::t => some t
    | _,_ => none
  let ⟨.word x,false⟩::t := t | none
  guard (x = name)
  nat (← tokens [.eq,.lc,.word "value",.colon] t)

def header (k : Family) (ts : Tokens) : Option Tokens :=
  tokens (member k ++ [.lp,.rp,.lc]) ts

def raising : Tokens → Option (Text × Tokens)
  | ⟨.word "throw",_⟩::⟨.word "new",false⟩::t => makeError (⟨.word "new",false⟩::t)
  | _ => none

def returning : Tokens → Option (Nat × Tokens)
  | ⟨.word "return",_⟩::⟨.number n,false⟩::⟨.semi,_⟩::t => do
    guard (n ≤ 65535)
    pure (n,t)
  | _ => none

def returningX (ts : Tokens) : Option (Nat × Nat × Tokens) := do
  let (n,t) ← binding .async "x" ts
  let t ← header .async (← tokens [.comma] t)
  let (r,t) ← returning t
  pure (n,r,← literalEnd t)

def second (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← binding .sync "y" ts
  pure (n,← header .sync (← tokens [.comma] t))

def ordinary (n : Nat) (ts : Tokens) : Option (Program × Tokens) := do
  let t ← header .async ts
  match t with
  | ⟨.word "throw",_⟩ :: _ =>
    let (msg,t) ← raising t
    let t ← literalEnd t
    match t with
    | ⟨.word "using",_⟩ :: _ =>
      let (y,t) ← second t
      let (r,t) ← returning t
      pure (.mixed false n y r msg,← literalEnd t)
    | _ => pure (.method .direct n msg,t)
  | _ =>
    let (r,t) ← returning t
    let t ← literalEnd t
    match t with
    | ⟨.word "using",_⟩ :: _ =>
      let (y,t) ← second t
      let (msg,t) ← raising t
      pure (.mixed true n y r msg,← literalEnd t)
    | _ =>
      let (msg,t) ← raising t
      pure (.user false n r msg,t)

def normal (ts : Tokens) : Option (Program × Tokens) := do
  let (n,t) ← binding .async "x" ts
  let t ← tokens [.comma] t
  match t with
  | ⟨.word "async",_⟩::⟨.lb,false⟩::tail =>
    let t ← header .async (⟨.lb,false⟩::tail)
    let t ← tokens [.word "await",.number 0,.semi] t
    let (msg,t) ← raising t
    pure (.method .delayed n msg,← literalEnd t)
  | ⟨.lb,_⟩::⟨.word "Symbol",_⟩::⟨.dot,_⟩::⟨.word "dispose",_⟩::_ =>
    let (msg,t) ← raising (← header .sync t)
    pure (.method .fallback n msg,← literalEnd t)
  | _ => ordinary n t

def body (array : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  if array then
    let (n,t) ← binding .async "x" ts
    let t ← tokens [.rc,.semi,.word "values",.dot,.word "push",.lp] t
    let (v,t) ← nat t
    pure (.absent n v,← tokens [.rp,.semi] t)
  else
    match ts with
    | ⟨.word "throw",_⟩ :: _ =>
      let (msg,t) ← raising ts
      let (n,r,t) ← returningX t
      pure (.user true n r msg,t)
    | _ => normal ts

def optionalSemi : Tokens → Tokens
  | ⟨.semi,_⟩::t => t
  | t => t

def assertion (target name : String) (ts : Tokens) : Option Tokens := do
  let t ← tokens [.word "await",.word "assert",.dot,.word "throwsAsync",.lp,.word target,
    .comma,.lp,.rp] ts
  let ⟨.arrow,false⟩::t := t | none
  let (_,t) ← message (← tokens [.word name,.lp,.rp,.comma] t)
  tokens [.rp] t

def program (ts : Tokens) : Option Program := do
  let t ← harness ts
  let array := match t with | ⟨.word "let",_⟩::_ => true | _ => false
  let t ← if array then tokens [.word "let",.word "values",.eq,.lb,.rb,.semi] t else some t
  let (name,t) ← takeName (← asyncHead t)
  let (p,t) ← body array (← tokens [.lp,.rp,.lc] t)
  let t ← assertion p.target name (optionalSemi (← tokens [.rc] t))
  let [] ← tokens [.rc,.rp,.semi] (optionalSemi t) | none
  pure p
end Decode

abbrev parse := Decode.program

end JsProof.Test262.ErmAbrupt
