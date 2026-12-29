import Test262UsingThrowBody
import Test262UsingScopeRead
import Test262ResourceEffectParse

/-!
Read complete Script source independently of names and hashes. No restricted line break may occur after throw, using, await before using, or async before its method or function. Throw sites and references in the catch assertions are parsed independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingThrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

namespace Read
open AsyncFromSync (take start)
open ResourceEffect.Parse (name symbol wrapper identity)
open UsingScope.Read (asyncFunction asyncHead)

def constructorUse (t : Tokens) : Option Tokens :=
  take [.word "new",.word "MyError",.lp,.rp,.semi] t

def errorName (s : String) : Bool := ["error1","error2","error3"].contains s

def ending (bound : Bool) (t : Tokens) : Option (Exit × Tokens) := do
  if let some t := take [.rc] t then return (.empty,t)
  let t ← start "throw" t
  if bound then
    let (x,t) ← name t
    guard (errorName x)
    return (.named x,← take [.semi,.rc] t)
  return (.fresh,← take [.rc] (← constructorUse t))

def declaration (a bound first : Bool) (t : Tokens) : Option (Exit × Tokens) := do
  let t ← if a then start "await" t else some t
  let x := if first then "_1" else "_2"
  let t ← take [.word x,.eq,.lc] (← start "using" t)
  let method := a && first
  let t ← if method then start "async" t else some t
  let (k,t) ← symbol t
  guard (k = UsingOrder.hint method)
  let (e,t) ← ending bound (← take [.lc] t)
  return (e,← take [.rc,.semi] t)

def block (a bound : Bool) (t : Tokens) : Option (Block × Tokens) := do
  let (x,t) ← declaration a bound true t
  let (y,t) ← declaration a bound false t
  let (z,t) ← ending bound t
  return (⟨x,y,z⟩,t)

def assertion (a : Bool) (t : Tokens) : Option (Block × Tokens) := do
  let t ← if a then take [.word "await"] t else some t
  let method := if a then "throwsAsync" else "throws"
  let t ← take [.word "assert",.dot,.word method,.lp,.word "MyError",.comma] t
  let t ← if a then asyncFunction t else take [.word "function",.lp,.rp,.lc] t
  let (b,t) ← block a false t
  return (b,← take [.rp,.semi] t)

def series (a : Bool) (t : Tokens) : Option (Checks × Tokens) := do
  let (x,t) ← assertion a t
  let (y,t) ← assertion a t
  let (z,t) ← assertion a t
  return (.series x y z,t)

def declare (x : String) (t : Tokens) : Option Tokens := do
  constructorUse (← take [.word "const",.word x,.eq] t)

def chain (a : Bool) (t : Tokens) : Option (Checks × Tokens) := do
  let t ← declare "error1" t
  let t ← declare "error2" t
  let t ← declare "error3" t
  let (b,t) ← block a true (← take [.word "try",.lc] t)
  let t ← take [.word "catch",.lp,.word "e",.rp,.lc] t
  let u := [Runtime.Lexeme.word "e"]
  let v := u ++ [.dot,.word "suppressed"]
  let (one,t) ← identity (u ++ [.dot,.word "error"]) (← wrapper false u t)
  let (two,t) ← identity (v ++ [.dot,.word "error"]) (← wrapper false v t)
  let (three,t) ← identity (v ++ [.dot,.word "suppressed"]) t
  guard (errorName one && errorName two && errorName three)
  return (.chain b one two three,← take [.rc] t)

end Read

def parse (t : Tokens) : Option Program := do
  let head := UsingScope.Read.asyncHead t
  let a := head.isSome
  let (_,t) ← ResourceEffect.Parse.errorClass (head.getD t)
  let (checks,t) ← Read.series a t <|> Read.chain a t
  let t ← if a then AsyncFromSync.take [.rc,.rp,.semi] t else some t
  guard t.isEmpty
  return ⟨a,checks⟩
end JsProof.Test262.UsingThrow
