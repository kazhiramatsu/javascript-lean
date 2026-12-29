import Test262UsingLoopInput
import Test262UsingAbortedRead

/-!
Only a synchronous generator with one yield is admitted. For-of and the classical for-loop have different lexical lifetimes. Read boolean expectations independently from writes and require the restricted lines after using, await, yield and before postfix ++.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingLoop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := UsingAborted.lexAll

namespace Read
open AsyncFromSync (take start tight booleanToken)
open UsingAccess.Read (assertionEnd)

def introVar (name : String) : List Runtime.Lexeme :=
  [.word "var",.word name,.eq,.word "false",.semi]

def snapshot (name : String) : List Runtime.Lexeme :=
  [.word name,.eq,.word "resource",.dot,.word "disposed",.semi]

def binding (a : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp] t
  let t ← if a then start "await" t else some t
  take [.word "_"] (← start "using" t)

def expect (path : List Runtime.Lexeme) (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take ResourceConstruct.Parse.same t
  let t ← take path t
  let (b,t) ← booleanToken (← take [.comma] t)
  return (b,← assertionEnd t)

def classic (a : Bool) (t : Tokens) : Option (Case × Tokens) := do
  let t ← take [.word "var",.word "i",.eq,.number 0,.semi,.word "var",.word inside,.semi] t
  let t ← take [.eq,.word "resource",.semi,.word "i",.word "<",.number 1,.semi,.word "i"]
    (← binding a t)
  let t ← take [.increment,.rp,.lc] (← tight t)
  let t ← take [.rc] (← take (snapshot inside) t)
  let (during,t) ← expect [.word inside] t
  let (after,t) ← expect [.word "resource",.dot,.word "disposed"] t
  return (.classic during after,t)

def iterator (a : Bool) (t : Tokens) : Option (Case × Tokens) := do
  let t ← take (introVar duringBody) t
  let t ← take (introVar beforeYield) t
  let t ← take (introVar resumed) t
  let t ← take [.word "function",.star,.word "g",.lp,.rp,.lc] t
  let t ← take (snapshot beforeYield) t
  let t ← take [.word "resource",.semi] (← start "yield" t)
  let t ← take [.rc] (← take (snapshot resumed) t)
  let t ← take [.word "of",.word "g",.lp,.rp,.rp,.lc] (← binding a t)
  let t ← take [.rc] (← take (snapshot duringBody) t)
  let (before,t) ← expect [.word beforeYield] t
  let (during,t) ← expect [.word duringBody] t
  let (after,t) ← expect [.word resumed] t
  return (.iterator before during after,t)
end Read

def parse (t : Tokens) : Option Program := do
  let head := UsingScope.Read.asyncHead t
  let a := head.isSome
  let (k,t) ← UsingAborted.Read.resource a (head.getD t)
  let (checks,t) ← Read.classic a t <|> Read.iterator a t
  let t ← if a then AsyncFromSync.take [.rc,.rp,.semi] t else some t
  guard t.isEmpty
  return ⟨a,k,checks⟩
end JsProof.Test262.UsingLoop
