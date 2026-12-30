import Test262TemporalLex
import ObjectIntlMathRange

/-!
Single default NumberFormat or PluralRules receiver. Read each signed operand, bound its exact decimal magnitude, and keep the expected type and message. BigInt tokens are parsed directly with the decimal BigInt lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMathRange
open Values Objects


open TemporalLex (Reader take)
open Intl.MathRange (Method)
open Intl.Options (ascii)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

inductive Literal where
  | number (negative : Bool) (n : Nat)
  | bigint (negative : Bool) (n : Nat)
  | infinity (negative : Bool)
  | nan
  deriving Repr,Lean.ToExpr,DecidableEq

def Literal.raw : Literal → Datum
  | .number neg n => .number (if neg then (Number.ofNat n).negate else .ofNat n)
  | .bigint neg n => .big (if neg then -Int.ofNat n else Int.ofNat n)
  | .infinity neg => .number (if neg then .negInfinity else .posInfinity)
  | .nan => .number .nan

def unsigned (neg : Bool) : Reader Literal
  | ⟨.js (.number n),_⟩::t => if n ≤ 9007199254740991 then some (.number neg n,t) else none
  | ⟨.big n,_⟩::t => some (.bigint neg n,t)
  | ⟨.js (.word "Infinity"),_⟩::t => some (.infinity neg,t)
  | ⟨.js (.word "NaN"),_⟩::t => some (.nan,t)
  | _ => none

def literal : Reader Literal
  | ⟨.js .minus,_⟩::ts => unsigned true ts
  | ts => unsigned false ts

structure Row where
  left : Literal
  right : Literal
  expected : Text
  deriving Repr,Lean.ToExpr

structure Program where
  method : Method
  rows : List Row
  deriving Repr,Lean.ToExpr

def name : Method → String
  | .plural => "pr"
  | _ => "nf"

def message : Method → String
  | .plural => "should not throw RangeError"
  | .parts => "should return object not throw RangeError"
  | .text => "should return string not throw RangeError"

def head (m : Method) := take [.word "const",.word (name m),.eq,.word "new",.word "Intl",.dot,
    .word m.base.service.name,.lp,.rp,.semi]

def row (m : Method) (ts : Tokens) : Option (Row × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word (name m),.dot,
    .word m.base.name,.lp] ts
  let (x,t) ← literal t
  let (y,t) ← literal (← take [.comma] t)
  let ⟨.js (.str want),_⟩::t ← take [.rp,.comma] t | none
  return (⟨x,y,want⟩,← take [.comma,.str (ascii (message m)),.rp,.semi] t)

def rows (m : Method) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (r,t) ← row m t
    return r::(← rows m fuel t)

def read (m : Method) (ts : Tokens) : Option Program := do
  let t ← head m ts
  let xs ← rows m t.length t
  guard (!xs.isEmpty)
  return ⟨m,xs⟩

def parse (ts : Tokens) :=
  read .text ts <|> read .parts ts <|> read .plural ts

end JsProof.Test262.IntlMathRange
