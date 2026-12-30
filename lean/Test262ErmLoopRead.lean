import Test262ErmLoopFrame

/-!
The header selects an exact loop shape. Neither the appended value nor any compareArray observation is inferred from the header.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLoop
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
open ErmOrder (Method)


open ErmFlow (acquire Registered registered)
open ResourceEffect (lookup ref)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (word)
open ErmClosed.Decode (harness)
open ErmAbrupt.Decode (header)

def atom : Tokens → Option (Atom × Tokens)
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 65535)
    pure (.index n,t)
  | ⟨.str v,_⟩::t => some (.text v,t)
  | _ => none

def expected : Nat → Tokens → Option (List Atom × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← atom ts
    match t with
    | ⟨.rb,_⟩::more => pure ([v],more)
    | ⟨.comma,_⟩::more =>
      let (vs,rest) ← expected n more
      pure (v::vs,rest)
    | _ => none

def clause (name : String) (ts : Tokens) : Option (Header × Tokens) := do
  let t ← tokens [.word "for",.lp,.word "let",.word "i"] ts
  let values : List Lexeme := [.lb,.number 0,.comma,.number 1,.rb,.rp,.lc]
  if name = "forInStatementValues" then
    pure (.keys,← tokens (.word "in"::values) t)
  else if name = "forOfStatementValues" then
    pure (.values,← tokens (.word "of"::values) t)
  else
    guard (name = "forStatementValues")
    let t ← tokens [.eq,.number 0,.semi,.word "i",.word "<",.number 3,.semi,.word "i"] t
    let ⟨.increment,false⟩::t := t | none
    pure (.counter,← tokens [.rp,.lc] t)

def iteration (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.word "await",_⟩::⟨.word "using",false⟩::⟨.word "x",false⟩::t := ts | none
  let t ← tokens [.eq,.lc,.word "value",.colon,.word "i",.comma] t
  let t ← header .async t
  tokens [.word name,.dot,.word "push",.lp,.word "this",.dot,.word "value",.rp,
    .semi,.rc,.rc,.semi,.rc] t

def program (ts : Tokens) : Option Program := do
  let (log,t) ← word (← tokens [.word "let"] (← harness ts))
  let (k,t) ← clause log (← tokens [.eq,.lb,.rb,.semi] t)
  let (v,t) ← atom (← tokens [.word log,.dot,.word "push",.lp] (← iteration log t))
  let t ← tokens [.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,.word log,.comma,.lb] t
  let (xs,t) ← expected 5 t
  let [] ← tokens [.rp,.semi,.rc,.rp,.semi] t | none
  pure ⟨k,v,xs⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmLoop
