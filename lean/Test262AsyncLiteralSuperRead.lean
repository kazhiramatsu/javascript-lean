import Test262LiteralSuperLayout
import Test262LiteralMethodCallRead
import Test262AsyncEdgeComplete

/-!
A single await receives either the body-level super call or its previously evaluated default parameter. The grammar binds both locals and requires both completion arms. Automatic semicolon insertion between declarations requires an actual line boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncLiteralSuper
open Values (Text)
open LiteralMethod.Read (take whole arrowless text same close)

abbrev Tokens := Runtime.Tokens

def lex := LiteralMethod.lex

structure Program where
  parameter : Bool
  returned : Text
  expected : Text
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def terminator : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨x,true⟩::t => some (⟨x,true⟩::t)
  | _ => none

def superMethod := take [.word "super",.dot,.word "method",.lp,.rp]

def body : Tokens → Option (Bool × Tokens)
  | ⟨.rp,_⟩::t => do
    let t ← take [.lc,.word "var",.word "x",.eq,.word "await"] t
    pure (false,← take [.semi] (← superMethod t))
  | ts => do
    let t ← superMethod (← take [.word "x",.eq] ts)
    let t ← take [.rp,.lc,.word "var",.word "y",.eq,.word "await",.word "x",.semi] t
    pure (true,t)

def chain (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "child",.comma,
    .word "sup",.rp,.semi] ts
  let t ← take [.word "child",.dot,.word "method",.lp,.rp,.dot,.word "then",.lp] t
  take [.word "$DONE",.comma,.word "$DONE",.rp,.semi] t

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "sup",.eq,.lc,.word "method",.lp,.rp,.lc] ts
  let (v,t) ← text (← arrowless t)
  let t ← Read.terminator (← take [.semi,.rc,.rc] t)
  let ⟨.word "method",false⟩::t ← take [.word "var",.word "child",.eq,.lc,.word "async"] t | none
  let (parameter,t) ← Read.body (← take [.lp] t)
  let localName := if parameter then "y" else "x"
  let (expected,t) ← text (← take [.word localName,.comma] (← same t))
  let t ← Read.terminator (← take [.rc,.rc] (← close t))
  whole ⟨parameter,v,expected⟩ (← Read.chain t)

end JsProof.Test262.AsyncLiteralSuper
