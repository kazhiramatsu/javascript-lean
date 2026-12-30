import Test262SmAwaitParamsGoal

/-!
Closed direct-eval sources. Require tight async headers and arrows, consume the containing function and helper declarations, and recover every literal as an entire Script. No successful evaluation enters a generated function body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAwaitParams
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := HarnessSelf.lex

def opening : Tokens → Option (Flavor × Tokens)
  | ⟨.word "function",_⟩::ts => some (.ordinary,ts)
  | ⟨.word "async",_⟩::⟨.word "function",false⟩::⟨.star,_⟩::ts => some (.asyncGen,ts)
  | ⟨.word "async",_⟩::⟨.word "function",false⟩::ts => some (.asynchronous,ts)
  | ⟨.word "async",_⟩::⟨.lp,false⟩::ts => some (.asyncArrow,⟨.lp,false⟩::ts)
  | _ => none

def parameters (f : Flavor) (ts : Tokens) : Option Tokens := do
  let rest ← take [.rp] ts
  if f = .asyncArrow then take [.arrow,.lc] (← tight rest)
  else take [.lc] rest

def layer : Nat → Form → Tokens → Option (Goal × Tokens)
  | 0,_,_ => none
  | n+1,form,tokens => do
    let (kind,ts) ← opening tokens
    let rest ← match form with
      | .declaration => do
          guard (kind ≠ .asyncArrow)
          take [.word "f",.lp] ts
      | .binding => take [.lp] ts
      | .expression => do
          guard (kind = .asyncArrow)
          take [.lp] ts
    if let some init := take [.word "a",.eq] rest then
      let (inner,after) ← match init with
        | ⟨.word "await",_⟩::xs => some (.leaf .bare,xs)
        | _ => layer n .binding init
      pure (.formal kind inner, ← take [.rc] (← parameters kind after))
    else
      let body ← parameters kind rest
      if let some tail := take [.word "await",.number 1,.semi,.rc] (← tightBeforeOperand body) then
        pure (.body kind (.leaf .awaitOne), tail)
      else
        let assigned ← match body with
          | ⟨.word "let",_⟩::xs => take [.word "a",.eq] xs
          | _ => take [.word "a",.eq] body
        let (inner,after) ← layer n .binding assigned
        pure (.body kind inner, ← take [.semi,.rc] after)
where
  tightBeforeOperand : Tokens → Option Tokens
    | ⟨.word "await",_⟩::⟨.number _,true⟩::_ => none
    | xs => some xs

def classify (ts : Tokens) : Option Code := do
  let (kind,rest) := match ts with
    | ⟨.word "let",_⟩::⟨.word "f",_⟩::⟨.eq,_⟩::xs => (Form.binding,xs)
    | ⟨.word "async",_⟩::⟨.lp,false⟩::_ => (.expression,ts)
    | _ => (.declaration,ts)
  let (goal,[]) ← layer (rest.length+1) kind rest | none
  pure ⟨kind,goal⟩

def decode (s : Text) := (AnnexConflict.rescan s).bind classify

theorem decoded {s c} (read : decode s = some c) :
    ∃ ts, AnnexConflict.Recovered s ts ∧ classify ts = some c := by
  obtain ⟨ts,scanned,inner⟩ := GeneratorMeta.unpack read
  exact ⟨ts,AnnexConflict.rescan_sound scanned,inner⟩

def label := ascii "await expression can't be used in parameter"

def start (ts : Tokens) : Option Tokens := do
  let a ← take [.word "test",.lp,.rp,.semi,.word "function",.word "test",.lp,.rp,.lc,
    .word "let",.word "testAwaitInDefaultExprOfAsyncFunc",.eq,.lp,.word "code",.rp] ts
  let b ← take [.arrow,.lc,.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",
    .comma,.lp,.rp] (← tight a)
  let c ← take [.arrow,.word "eval",.lp,.word "code",.rp,.comma,.str label,.rp,.semi,.rc,
    .semi,.word "let",.word "testNoException",.eq,.lp,.word "code",.rp] (← tight b)
  take [.arrow,.lc,.word "eval",.lp,.word "code",.rp,.semi,.rc,.semi] (← tight c)

structure Input where
  source : Text
  code : Code
  normal : Bool
  deriving Repr, Lean.ToExpr

abbrev Program := List Input

def calls : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[⟨.rc,_⟩] => some []
  | n+1,⟨.word name,_⟩::⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::ts => do
    guard (name = "testNoException" ∨ name = "testAwaitInDefaultExprOfAsyncFunc")
    let code ← decode s
    let rest ← calls n ts
    pure (⟨s,code,decide (name = "testNoException")⟩::rest)
  | _+1,_ => none

def parse (ts : Tokens) : Option Program := do
  let tail ← start ts
  calls (tail.length+1) tail

end JsProof.Test262.SmAwaitParams
