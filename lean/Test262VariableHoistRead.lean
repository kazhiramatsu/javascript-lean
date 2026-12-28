import Test262VariableHoistProgram
import Test262ForInGuardLex
import Test262GlobalNames

/-!
Parse the pre-declaration probes and the declaration tree independently. The catch parameter is never read as a probe identifier. The final bare eval declaration permits automatic semicolon insertion at the nested end of input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableHoist
open Objects
open GeneratorMeta (key unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)

def identifier : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::ts => do
    guard (Realm.scriptIdentifier x && x != "e")
    pure (x,ts)
  | _ => none

def self (ts : Tokens) : Option (Key × Tokens) := do
  let (x,ts) ← identifier ts
  pure (key x,← take [.eq,.word x,.semi] ts)

def sequence : Nat → Tokens → Option (List Key × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (k,ts) ← self ts
    match ts with
    | ⟨.rc,_⟩::more => pure ([k],more)
    | _ =>
      let (rest,t) ← sequence n ts
      pure (k::rest,t)

def boundary := take [.word "catch",.lp,.word "e",.rp,.lc]

def optionalSemi : Tokens → Tokens
  | ⟨.semi,_⟩::ts => ts
  | ts => ts

def assertion (ts : Tokens) : Option (List Key × Tokens) := do
  let (steps,ts) ← sequence 16 (← take [.word "try",.lc] ts)
  let ts ← boundary ts
  let tail ← ForInGuard.testError [] ts <|>
    ForInGuard.testError [.plus,.word "e",.dot,.word "message"] ts
  pure (steps,optionalSemi (← take [.rc] tail))

def layout : Nat → Tokens → Option (Layout × Tokens)
  | 0,_ => none
  | n+1,ts =>
    match ts with
    | ⟨.word "var",_⟩::rest => do
      let (x,t) ← identifier rest
      pure (.bare (key x),← take [.semi] t)
    | ⟨.word "try",_⟩::⟨.lc,_⟩::rest => do
      let (left,t) ← layout n rest
      let (right,u) ← layout n (← boundary (← take [.rc] t))
      pure (.inside left right,← take [.rc] u)
    | _ => none

def lastLayout : Tokens → Option Layout
  | ⟨.word "for",_⟩::⟨.lp,_⟩::⟨.word "var",_⟩::ts => do
    let (x,t) ← identifier ts
    let [] ← take [.semi,.semi,.rp,.lc,.word "break",.semi,.rc] t | none
    pure (.header (key x))
  | ⟨.word "for",_⟩::ts => do
    let (x,t) ← identifier (← take [.lp,.semi,.semi,.rp,.lc,.word "break",.semi,.word "var"] ts)
    let [] ← take [.semi,.rc] t | none
    pure (.afterBreak (key x))
  | ⟨.word "do",_⟩::⟨.word "var",_⟩::ts => do
    let (x,t) ← identifier ts
    let [] ← take [.semi,.word "while",.lp,.word "false",.rp,.semi] t | none
    pure (.once (key x))
  | ts => do
    let (.inside b c,t) ← layout 8 ts | none
    let [] := optionalSemi t | none
    pure (.inside b c)

def tail : Nat → List (List Key) → Tokens → Option Program
  | 0,_,_ => none
  | n+1,rev,ts =>
    match assertion ts with
    | some (actions,rest) => tail n (actions::rev) rest
    | none => do pure (.script rev.reverse (← lastLayout ts))

def scriptProgram (ts : Tokens) : Option Program := do
  let (actions,ts) ← assertion ts
  tail 8 [actions] ts

def nested (units : Values.Text) : Option String := do
  guard (units.all (fun c => c < 128))
  guard ((ScopeEval.Inner.code units).map Char.toNat = units)
  let ts ← Runtime.Lex.scan false (units.length+1) false (ScopeEval.Inner.code units)
  let (x,ts) ← identifier (← take [.word "var"] ts)
  let [] := optionalSemi ts | none
  pure x

def delayed (ts : Tokens) : Option Program := do
  let (x,ts) ← self (← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",
    .comma,.word "function",.lp,.rp,.lc] ts)
  let (units,ts) ← textToken (← take [.rc,.rp,.semi,.word "eval",.lp] ts)
  let (last,[]) ← assertion (← take [.rp,.semi] ts) | none
  pure (.delayed x (← nested units) last)

def read (mode : Mode) (ts : Tokens) : Option Program := do
  let p ← scriptProgram ts <|> delayed ts
  guard (family p = mode)
  pure p

theorem selected {mode ts p} (hit : read mode ts = some p) : family p = mode := by
  obtain ⟨_,_,hit⟩ := unpack hit
  obtain ⟨_,ok,hit⟩ := unpack hit
  cases hit
  exact ScopeEval.allowed ok

end JsProof.Test262.VariableHoist
