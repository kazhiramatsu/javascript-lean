import Test262ArrayLocaleLex

/-!
Parse the bounded literal list and the variant that creates a hole
above the initial list and fills it via Array.prototype. Only the error
branch can refer to a diagnostic message. Its counter stays observable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ProtoRealm.Read (take Reader word)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
def lexAll := ArrayLocaleLex.lexAll

inductive Cell where
  | missing | nil | object
  deriving Repr, Lean.ToExpr

inductive Layout where
  | literal (items : List Cell)
  | inherited
  deriving Repr, Lean.ToExpr

structure Program where
  input : Layout
  expected : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def cell : Reader Cell
  | ⟨.word "undefined",_⟩::t => some (.missing,t)
  | ⟨.word "null",_⟩::t => some (.nil,t)
  | ⟨.word "obj",_⟩::t => some (.object,t)
  | _ => none

def list : Nat → Reader (List Cell)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← cell t
    if let some t := take [.rb] t then return ([x],t)
    let (rest,t) ← list n (← take [.comma] t)
    return (x::rest,t)

def start (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "n",.eq,.number 0,.semi,.word "var",.word "obj",
    .eq,.lc,.word "toLocaleString",.colon,.word "function",.lp,.rp,.lc,.word "n"] t
  let ⟨.increment,false⟩::t := t | none
  take [.rc,.rc,.semi] t

def contents : Reader Layout := fun t => do
  if let some t := take [.word "var",.word "arr",.eq,.lb] t then
    let (xs,t) ← list 9 t
    return (.literal xs,← take [.semi,.word "arr"] t)
  let t ← take [.word "Array",.dot,.word "prototype",.lb,.number 1,.rb,.eq,.word "obj",.semi] t
  let t ← take [.word "var",.word "x",.eq,.lb,.word "obj",.rb,.semi,.word "x",.dot,
    .word "length",.eq,.number 2,.semi,.word "x"] t
  return (.inherited,t)

def done (t : Tokens) : Option Nat := do
  let t ← take [.dot,.word "toLocaleString",.lp,.rp,.semi,.word "if",.lp,.word "n",
    .word "!=="] t
  let ⟨.number n,_⟩::t := t | none
  let ⟨.word "new",false⟩::t ← take [.rp,.lc,.word "throw"] t | none
  let ⟨.str _,_⟩::t ← take [.word "Test262Error",.lp] t | none
  let [] ← take [.plus,.lp,.word "n",.rp,.rp,.semi,.rc] t | none
  return n

end Read

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← Read.contents (← Read.start ts)
  return ⟨a,← Read.done t⟩
end JsProof.Test262.ArrayLocaleElements
