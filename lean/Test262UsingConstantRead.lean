import Test262UsingScopeRead

/-!
Only the assignment in an update clause or at the start of a for-of body is admitted. Both heads bind a non-pattern identifier and the initializer is null. Preserve the different positions of the parenthesized head and the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingConstant
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

structure Program where
  async : Bool
  iterated : Bool
  deriving Repr, Lean.ToExpr

namespace Read
open AsyncFromSync (start take)

def assertion (a : Bool) (fault : String) (t : Tokens) : Option Tokens := do
  if a then UsingScope.Read.asyncFunction (← take [.word "await",.word "assert",.dot,
    .word "throwsAsync",.lp,.word fault,.comma] t)
  else take [.word "assert",.dot,.word "throws",.lp,.word fault,.comma,.word "function",
    .lp,.rp,.lc] t

def endAssertion (a : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.rc,.rp,.semi] t
  if a then take [.rc,.rp,.semi] t else some t

def head (a : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp] t
  let t ← if a then start "await" t else some t
  start "using" t

def rhs (t : Tokens) :=
  take [.eq,.lc,.lb,.word "Symbol",.dot,.word "dispose",.rb,.lp,.rp,.lc,.rc,.rc] t

def loop (t : Tokens) : Option (Bool × Tokens) := do
  if let some s := take [.word "x",.word "of",.lb,.word "null",.rb,.rp,.lc,.word "x"] t then
    return (true,← take [.semi,.rc] (← rhs s))
  let s ← take [.word "i",.eq,.word "null",.semi,.word "i",.same,.word "null",.semi,.word "i"] t
  return (false,← take [.rp,.lc,.rc] (← rhs s))

end Read

def parse (t : Tokens) : Option Program := do
  let body := UsingScope.Read.asyncHead t
  let a := body.isSome
  let t ← Read.assertion a "TypeError" (body.getD t)
  let (b,t) ← Read.loop (← Read.head a t)
  let [] ← Read.endAssertion a t | none
  return ⟨a,b⟩
end JsProof.Test262.UsingConstant
