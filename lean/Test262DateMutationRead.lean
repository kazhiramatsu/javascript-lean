import Test262DateHookWrite
import Test262DateGetterCheck

/-!
The code inside valueOf is part of the input. It must update the same
date. A line terminator may precede neither postfix ++ nor the returned
operand. Bind the captured result separately from a later getTime call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateMutation
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open TemporalLex (Tokens Reader take endTest word)
open DateExpr.Parser (expr signed)
open DateGetter.Parser (fields)

structure Setup where
  method : Method
  values : List Epoch
  deriving Lean.ToExpr

inductive Replacement where
  | nan
  | millis (e : DateExpr.Expr)
  deriving Lean.ToExpr

inductive Claim where
  | result (same : Bool)
  | stored
  | getter (m : Method) (expected : Epoch)
  deriving Lean.ToExpr

structure Program where
  start : Dates.Input
  setup : Option Setup
  input : Replacement
  answer : Int
  method : Method
  count : Nat
  claims : List Claim
  deriving Lean.ToExpr

namespace Parser

def method (t : Tokens) : Option (Method × Tokens) := do
  let (s,t) ← word (← take [.word "dt",.dot] t)
  return (← Method.read s,← take [.lp] t)

def setup (ts : Tokens) : Option (Option Setup × Tokens) := do
  let some (m,t) := method ts | return (none,ts)
  let (xs,t) ← fields 4 t
  return (some ⟨m,xs.map Epoch.finite⟩,← take [.semi] t)

def replacement (ts : Tokens) : Option (Replacement × Tokens) := do
  if let some t := take [.word "NaN"] ts then return (.nan,t)
  let (e,t) ← expr ts
  return (.millis e,t)

def closure (ts : Tokens) : Option ((Replacement × Int) × Tokens) := do
  let t ← take [.word "var",.word "valueOfCalled",.eq,.number 0,.semi,.word "var",.word "value",
    .eq,.lc,.word "valueOf",.lp,.rp,.lc,.word "valueOfCalled"] ts
  let t ← take [.increment,.semi,.word "dt",.dot,.word "setTime",.lp] (← DateBrand.Read.tight t)
  let (input,t) ← replacement t
  let t ← take [.rp,.semi,.word "return"] t
  let (answer,t) ← signed (← DateBrand.Read.tight t)
  return ((input,answer),← take [.semi,.rc,.rc,.semi] t)

def claim (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take [.word "assert",.dot] ts
  if let some t := take [.word "notSameValue",.lp,.word "result",.comma,.word "NaN"] t then
    return (.result false,← endTest t)
  let t ← take [.word "sameValue",.lp] t
  if let some t := take [.word "result",.comma] t then
    if let some t := take [.word "NaN"] t then return (.result true,← endTest t)
    let t ← take [.word "dt",.dot,.word "getTime",.lp,.rp] t
    return (.stored,← endTest t)
  let (m,t) ← method t
  let (.numeric n,t) ← DateGetter.Parser.expected false (← take [.rp,.comma] t) | none
  return (.getter m n,← endTest t)

def claims : Nat → Tokens → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← claim t
    return x::(← claims n t)
end Parser

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "dt",.eq,.word "new",.word "Date",.lp] ts
  let (start,t) ← if let some t := take [.word "NaN"] t then
      pure (Dates.Input.invalid,t)
    else do
      let (n,t) ← signed t
      pure (Dates.Input.millis n,t)
  let (setup,t) ← Parser.setup (← take [.rp,.semi] t)
  let ((input,answer),t) ← Parser.closure t
  let (m,t) ← Parser.method (← take [.word "var",.word "result",.eq] t)
  let ⟨.js (.number count),_⟩::t ← take [.word "value",.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "valueOfCalled",.comma] t | none
  return ⟨start,setup,input,answer,m,count,← Parser.claims t.length (← endTest t)⟩

end JsProof.Test262.DateMutation
