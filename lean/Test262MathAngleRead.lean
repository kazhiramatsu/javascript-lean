import Test262MathAngleRun
import Test262MathNaNLex

/-!
Match the two loop forms. Preserve the sign of each zero, all source exponents, the array write order, the fixed and indexed operand positions and the diagnostic expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathAngle
open JsProof.Values JsProof.Objects
open MathNaN (array Put Own)

open MathNaN.Read (Words take write scalar advance assertion arrayDecl)

abbrev Tokens := MathNaN.Tokens
def lex := MathNaN.lex

namespace Read

def ascii (s : String) := (JsProof.bytes s).map Char.toNat
def indexed (name : String) : Words := [.word name,.lb,.word "i",.rb]

def define (varyY : Bool) (name : String) (ts : Tokens) :
    Option (Number × Number × Number × Tokens) := do
  let (a,t) ← write name 0 (← arrayDecl name ts)
  if varyY then
    let (b,t) ← write name 1 t
    let (c,t) ← write name 2 t
    return (a,b,c,t)
  let (c,t) ← write name 2 t
  let (b,t) ← write name 1 t
  return (a,b,c,t)

def loop (name : String) (ts : Tokens) : Option Tokens := do
  let count := name ++ "num"
  let ⟨.less,_⟩::t ← take [.word "var",.word count,.eq,.number 3,.semi,.word "for",.lp,
    .word "var",.word "i",.eq,.number 0,.semi,.word "i"] ts | none
  advance "i" (← take [.word count,.semi] t)

def note (varyY : Bool) (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take (indexed name) ts then return (false,t)
  let left := if varyY then "(" else "(-0, "
  let right := if varyY then ", Infinity)" else ")"
  let t ← take ([.str (ascii left),.plus] ++ indexed name ++ [.plus,.str (ascii right)]) ts
  return (true,t)

def core (varyY : Bool) (ts : Tokens) : Option Program := do
  let fixed := if varyY then "x" else "y"
  let name := if varyY then "y" else "x"
  let (v,t) ← scalar (← take [.word "var",.word fixed,.eq] ts)
  let (a,b,c,t) ← define varyY name (← take [.semi] t)
  let t ← loop name t
  let args := if varyY then indexed name ++ [.comma,.word fixed]
    else [.word fixed,.comma] ++ indexed name
  let (expected,t) ← scalar (← take (assertion ++ [.word "Math",.dot,.word "atan2",.lp] ++
    args ++ [.rp,.comma]) t)
  let (concat,t) ← note varyY name (← take [.comma] t)
  let [] ← take [.rp,.semi,.rc] t | none
  return ⟨varyY,v,a,b,c,expected,concat⟩

end Read

def parse (ts : Tokens) := Read.core true ts <|> Read.core false ts

end JsProof.Test262.MathAngle
