import Test262SmAwaitArrowSource

/-!
Read the complete script, including ordinary and asynchronous constructors, context map, template values, helpers, assertion labels and all six operation sites, in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAwaitArrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open SmAwaitParams (Flavor Goal Code Legal Store)

abbrev lex := TemplateValues.lex

def template (head tail : Text) (ts : Tokens) : Option Tokens := do
  let ((left,.hole),a) ← TemplateValues.Read.segment true ts | none
  let b ← take [.word "code"] a
  let ((right,.final),c) ← TemplateValues.Read.segment false b | none
  guard (left.cooked = some head ∧ right.cooked = some tail)
  pure c

def context (a : Bool) (ts : Tokens) : Option Tokens := do
  let ctor := Lexeme.word (if a then "AsyncFunction" else "Function")
  let t ← take [ctor,.colon,.lc,.word "constructor",.colon,ctor,.comma,
    .word "toSourceBody",.colon,.word "code"] ts
  let u ← template (before a false) (after false) (←take [.arrow] (←tight t))
  let v ← take [.comma,.word "toSourceParameter",.colon,.word "code"] u
  let w ← template (before a true) (after true) (←take [.arrow] (←tight v))
  take [.comma,.rc,.comma] w

def globals (ts : Tokens) : Option Tokens := do
  let k ← take [.word "var",.word "ieval",.eq,.word "eval",.semi,.word "var",
    .word "AsyncFunction",.eq,.word "async"] ts
  let l ← take [.word "function",.lp,.rp,.lc,.rc,.dot,.word "constructor",.semi,
    .word "var",.word "functionContext",.eq,.lc] (←tight k)
  take [.rc,.semi] (←context true (←context false l))

inductive Method where
  | dynamic | direct | indirect
  deriving Repr, DecidableEq, Lean.ToExpr

structure Job where
  method : Method
  parameter : Bool
  deriving Repr, Lean.ToExpr

def order : List Job :=
  [⟨.dynamic,false⟩,⟨.dynamic,true⟩,⟨.direct,false⟩,⟨.indirect,false⟩,
    ⟨.direct,true⟩,⟨.indirect,true⟩]

def Job.var (j : Job) := Lexeme.word (if j.parameter then "parameter" else "body")

def Job.action (j : Job) (ts : Tokens) : Option Tokens := do
  match j.method, j.parameter with
  | .dynamic,true =>
    let t ← template (ascii "x = ") [] (←take [.word "constructor",.lp] ts)
    take [.comma,.str [],.rp,.semi] t
  | .dynamic,false => take [.word "constructor",.lp,.word "code",.rp,.semi] ts
  | .direct,_ => take [.word "eval",.lp,j.var,.rp,.semi] ts
  | .indirect,_ => take [.word "ieval",.lp,j.var,.rp,.semi] ts

def Job.message (j : Job) : List Lexeme :=
  match j.method with
  | .dynamic => [.word "constructor",.dot,.word "name",.plus,.str (ascii ":"),.plus,.word "code"]
  | .direct => [.str (ascii "eval:"),.plus,j.var]
  | .indirect => [.str (ascii "indirect eval:"),.plus,j.var]

def Job.call (j : Job) (expectFail : Bool) (ts : Tokens) : Option Tokens := do
  if expectFail then
    let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.lp,.rp] ts
    let u ← j.action (←take [.arrow,.lc] (←tight t))
    take ([.rc,.comma] ++ j.message ++ [.rp,.semi]) u
  else j.action ts

def helper (expectFail : Bool) := Lexeme.word (if expectFail then "assertSyntaxError" else "assertNoSyntaxError")

def dispatch : List Job → Bool → Tokens → Option Tokens
  | [],_,ts => take [.rc] ts
  | j::js,b,ts => do dispatch js b (←j.call b ts)

def implementation (expectFail : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",helper expectFail,.lp,.word "kind",.comma,.word "code",.rp,.lc,
    .word "var",.lc,.word "constructor",.comma,.word "toSourceBody",.comma,
    .word "toSourceParameter",.rc,.eq,.word "functionContext",.lb,.word "kind",.rb,.semi] ts
  let u ← take [.word "var",.word "body",.eq,.word "toSourceBody",.lp,.word "code",.rp,.semi,
    .word "var",.word "parameter",.eq,.word "toSourceParameter",.lp,.word "code",.rp,.semi] t
  dispatch order expectFail u

def assertion (both : Bool) := if both then "assertSyntaxErrorBoth" else "assertSyntaxErrorAsync"

def invoke (both : Bool) (ts : Tokens) : Option Tokens :=
  take [.word "function",.word (assertion both),.lp,.word "code",.rp,.lc,
    helper both,.lp,.str (ascii "Function"),.comma,.word "code",.rp,.semi,
    helper true,.lp,.str (ascii "AsyncFunction"),.comma,.word "code",.rp,.semi,.rc] ts

structure Request where
  inner : Expr
  both : Bool
  deriving Repr, Lean.ToExpr

abbrev Program := List Request

def calls : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,⟨.word fn,_⟩::⟨.lp,_⟩::⟨.str src,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::ts => do
    guard (fn = assertion true ∨ fn = assertion false)
    let inner ← expression src
    let rest ← calls n ts
    pure (⟨inner,decide (fn = assertion true)⟩::rest)
  | _+1,_ => none

def parse (ts : Tokens) : Option Program := do
  let t ← globals ts
  let u ← implementation false (←implementation true t)
  let v ← invoke true (←invoke false u)
  calls (v.length+1) v

end JsProof.Test262.SmAwaitArrow
