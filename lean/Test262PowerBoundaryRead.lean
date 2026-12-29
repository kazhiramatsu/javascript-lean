import Test262PowerBoundaryRun

/-!
Parse each product and its repeated expression in the throw branch. Preserve every sign, parenthesis, comparison, right operand and message. A minus on the right applies after the decimal conversion. Unadmitted exponents, multipliers, direct calls or comparator variants fail parsing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PowerBoundary
open Values (Text Number)
open GradualUnderflow (magnitude ulpPower exact_power)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

abbrev Tokens := Runtime.Tokens
def lex := GradualUnderflow.lex
open AsyncFromSync (take tight textToken)

namespace Parser

def sign : Tokens → Bool × Tokens
  | ⟨.minus,_⟩::t => (true,t)
  | t => (false,t)

def power (exponent : String) (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.word "Math",.dot,.word "pow",.lp] t
  take [.word "2",.comma,.word exponent,.rp,.rp] t

def first (neg : Bool) : Tokens → Option (Form × Tokens)
  | ⟨.lp,_⟩::⟨.lp,line⟩::t => do
    guard (!neg)
    let tail ← take [.minus,.word "1",.rp] (← power "53" (⟨.lp,line⟩::t))
    pure (.maximum,tail)
  | t =>
    (do pure (.large neg,← power "52" t)) <|>
    (do pure (.overflow neg,← power "53" t))

def expression : Tokens → Option (Form × Tokens)
  | ⟨.lp,_⟩::t => do
    let (neg,t) := sign t
    let (x,t) ← first neg (← take [.word "1",.star] t)
    let t ← power "971" (← take [.star] t)
    pure (x,← take [.rp] t)
  | t => do
    let (neg,t) := sign t
    let factor := if neg then "3" else "2"
    pure (.plain neg,← take [.word "1e+308",.star,.word factor] t)

def right (ts : Tokens) : Option (Expected × Tokens) := do
  let (neg,t) := sign ts
  match t with
  | ⟨.word "Infinity",_⟩::u => pure (.infinity neg,u)
  | _ =>
    let (n,t) ← GradualUnderflow.constant t
    pure (.numeral neg n,t)

def statement (ts : Tokens) : Option (Probe × Tokens) := do
  let (lhs,t) ← expression (← take [.word "if",.lp] ts)
  let (rhs,t) ← right (← take [.word "!=="] t)
  let t ← take [.rp,.lc,.word "throw"] t
  let t ← take [.word "new",.word "Test262Error",.lp] (← tight t)
  let (label,t) ← textToken t
  let (again,t) ← expression (← take [.plus,.lp] t)
  guard (again = lhs)
  let t ← take [.rp,.rp,.semi,.rc] t
  pure (⟨lhs,rhs,label⟩,t)

def program : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,u) ← statement t
    pure (p::(← program n u))

end Parser

def parse := Parser.program 8

end JsProof.Test262.PowerBoundary
