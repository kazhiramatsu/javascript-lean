import Test262ArrayLocaleElementsArgsRead

/-!
An ECMA-402 invocation table includes separate expected argument arrays. Both nullish loops bind all three fields. The spy is unconditional, has one rest binding, checks that array, and returns a string on the same line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlArrayInvoke
open Values Objects


open GeneratorMeta (ascii)
open ProtoRealm.Read (take Reader)
open ArrayLocaleElements.Args (Arg)
open ArrayLocaleElements.Args.Read (start loop sample args)
abbrev lexAll := ArrayLocaleLex.lexAll
abbrev Tokens := Runtime.Tokens

structure Row where
  label : Text
  args : List Arg
  expected : List Arg
  deriving Repr, Lean.ToExpr

structure Program where
  rows : List Row
  deriving Repr, Lean.ToExpr

namespace Read
def rows : Nat → Reader (List Row)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb,.semi] t then return ([],t)
    let ⟨.str s,_⟩::t ← take [.lc,.word "label",.colon] t | none
    let (xs,t) ← args 9 (← take [.comma,.word "args",.colon,.lb] t)
    let (ys,t) ← args 9 (← take [.comma,.word "expectedArgs",.colon,.lb] t)
    let (tail,t) ← rows n (← take [.rc,.comma] t)
    return (⟨s,xs,ys⟩::tail,t)

def skip (isNull : Bool) (t : Tokens) : Option Tokens := do
  let t ← sample (if isNull then "null" else "undefined") (← loop true t)
  take [.str [],.comma,.word "#label",.rp,.semi,.rc] t

def spy (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "spy",.eq,.lc,.word "toLocaleString",.lp,.word "...",
    .word "receivedArgs",.rp,.lc] (← loop true t)
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "receivedArgs",
    .comma,.word "expectedArgs",.comma,.word "#label",.rp,.semi,.word "return"] t
  let ⟨.str answer,false⟩::t := t | none
  guard (answer = ascii "ok")
  let t ← sample "spy" (← take [.semi,.rc,.rc,.semi] t)
  take [.str answer,.rp,.semi,.rc] t
end Read

def parse (ts : Tokens) : Option Program := do
  let (rows,t) ← Read.rows 17 (← start ts)
  let [] ← Read.spy (← Read.skip true (← Read.skip false t)) | none
  return ⟨rows⟩
end JsProof.Test262.IntlArrayInvoke
