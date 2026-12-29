import Test262DateArgumentObjectRun
import Test262DateCoercionRead

/-! Disjoint lexical names. The zero-argument IIFE returns its own
arguments object in both modes. No return line breaks allowed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateArgumentObject
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)

abbrev lexAll := DateCoercion.lexAll

def value : Reader Form
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.ordinary,t)
  | ⟨.lb,_⟩::⟨.rb,_⟩::t => some (.array,t)
  | t => do
    let t ← take [.lp,.word "function",.lp,.rp,.lc,.word "return"] t
    let ⟨.word "arguments",false⟩::t := t | none
    return (.arguments,← take [.semi,.rc,.lp,.rp,.rp] t)

def rows (x y : String) : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | k+1,t => do
    let (a,t) ← value (← take [.word y,.eq] t)
    let (.error isType,t) ← DateCoercion.expected x (← take [.semi] t) | none
    return ⟨a,isType⟩::(← rows x y k t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← DateCoercion.target ts
  let (y,t) ← DateCoercion.binding (x::DateCoercion.reserved) t
  let t ← DateCoercion.header x y (← take [.semi] t)
  guard (!t.isEmpty)
  rows x y 9 t

end JsProof.Test262.DateArgumentObject
