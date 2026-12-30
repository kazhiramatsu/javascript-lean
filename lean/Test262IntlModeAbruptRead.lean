import Test262IntlInvalidOptionsRead
import Test262IntlLocaleCut

/-!
Read all primitive literals and the symbolic binding from source.
The two callbacks may not replace a throw with a return, shift its
operand to another line, or name a distinct exception constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlModeAbrupt
open Values Objects


open GeneratorMeta (V)
open Objects.Intl.Options (ascii)
open PromiseMethod (take Reader)
open IntlReject.Read (throws endBody endAssert)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
def next := PromiseMethod.extra
def lexAll := IntlLocaleCut.lexAll next

structure Program where
  primitives : List V
  description : Text
  deriving Repr, Lean.ToExpr

def call (name : String) (ts : Tokens) : Option Tokens := do
  take [.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,.str (ascii "en"),
    .comma,.lc,.word "roundingMode",.colon] (← throws name ts)

def tail (t : Tokens) : Option Tokens := do
  endAssert (← endBody (← take [.rc] t))

def primitives : Nat → Reader (List V)
  | 0,_ => none
  | n+1,ts => do
    if let some t := take [.word "var",.word "symbol",.eq,.word "Symbol",.lp] ts then
      return ([],t)
    let (v,t) ← IntlInvalidOptions.Read.value (← call "RangeError" ts)
    let (vs,t) ← primitives n (← tail t)
    return (v::vs,t)

def variableCall (kind name : String) (ts : Tokens) : Option Tokens := do
  tail (← take [.word name] (← call kind ts))

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← primitives 21 ts
  let ⟨.str description,_⟩::t := t | none
  let t ← variableCall "TypeError" "symbol" (← take [.rp,.semi] t)
  let ⟨.word "new",false⟩::t ← take [.word "var",.word "brokenToString",.eq,.lc,.word "toString",
    .colon,.word "function",.lp,.rp,.lc,.word "throw"] t | none
  let t ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi] t
  let [] ← variableCall "Test262Error" "brokenToString" t | none
  return ⟨xs,description⟩

end JsProof.Test262.IntlModeAbrupt
