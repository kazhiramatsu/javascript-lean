import Test262MathApproxRun
import Test262MathNaNLex

/-!
Read all arguments, expected signed values and string expressions. The only lexical binding admitted for exponentiation is an exactly represented constant equal to the smallest signed 32-bit integer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathApprox
open JsProof.Values
open Binary64 (infinity)

open MathNaN.Read (take scalar assertion)
abbrev Tokens := MathNaN.Tokens
def lex := MathNaN.lex

def value : Tokens → Option (Number × Tokens)
  | ⟨.raw (.word "Number"),_⟩::⟨.raw .dot,_⟩::⟨.raw (.word name),_⟩::t => do
    let y ← match name with
      | "NaN" => some Number.nan
      | "NEGATIVE_INFINITY" => some Number.negInfinity
      | "POSITIVE_INFINITY" => some Number.posInfinity
      | _ => none
    return (y,t)
  | ts => scalar ts

def argument : Tokens → Option (Argument × Tokens)
  | ⟨.raw (.word "null"),_⟩::t => some (.null,t)
  | ⟨.raw (.word "undefined"),_⟩::t => some (.undef,t)
  | t => do
    let (v,t) ← value t
    return (.numeric v,t)

def logCall (base : Base) (ts : Tokens) : Option (Invocation × Tokens) := do
  let (x,t) ← argument ts
  return (.log base x,t)

def invocation (bound : Option Nat) (ts : Tokens) : Option (Invocation × Tokens) := do
  let ⟨.raw (.word op),_⟩::⟨.raw .lp,_⟩::t ← take [.word "Math",.dot] ts | none
  match op with
  | "log10" => logCall .ten t
  | "log2" => logCall .two t
  | "hypot" =>
    let ⟨.raw (.number a),_⟩::⟨.raw .comma,_⟩::⟨.raw (.number b),_⟩::t := t | none
    guard (a ≤ 2^53 && b ≤ 2^53)
    pure (.hypot a b,t)
  | "pow" =>
    let some exponent := bound | none
    let ⟨.raw (.number a),_⟩::t := t | none
    guard (a = 1 || a = 2)
    let t ← take [.comma,.word "INT32_MIN"] t
    pure (.power a exponent,t)
  | _ => none

def message : Tokens → Option (Text × Tokens)
  | ⟨.raw (.str u),_⟩::⟨.raw .plus,_⟩::⟨.raw (.str v),_⟩::t => some (u++v,t)
  | ⟨.raw (.str u),_⟩::t => some (u,t)
  | _ => none

def one (bound : Option Nat) (ts : Tokens) : Option (Assertion × Tokens) := do
  let (op,t) ← invocation bound (← take assertion ts)
  let (expected,t) ← value (← take [.rp,.comma] t)
  let (msg,t) ← message (← take [.comma] t)
  let t ← take [.rp,.semi] t
  return (⟨op,expected,msg⟩,t)

def sequence (bound : Option Nat) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (a,t) ← one bound t
    return a :: (← sequence bound fuel t)

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.raw (.word "const"),_⟩::t =>
    let ⟨.raw (.number e),_⟩::⟨.raw .semi,_⟩::t ← take [.word "INT32_MIN",.eq,.minus] t | none
    guard (e = 2^31)
    sequence (some e) 32 t
  | _ => sequence none 32 ts

end JsProof.Test262.MathApprox
