import Test262UsingScopeRead

/-!
The two methods in the object initializers are ordinary concise methods. No asynchronous function, then getter, or Promise constructor is hidden in the grammar. Parse the resolver identifier and its use together. A missing call and a throw are distinct executable controls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingThen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

inductive Response where
  | resolve (explicitArgument : Bool)
  | raise
  | idle
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  response : Response
  deriving Repr, Lean.ToExpr

namespace Read
open AsyncFromSync (take start)

def result (t : Tokens) : Option (Response × Tokens) := do
  if let some v := take [.word "resolve",.lp] t then
    let arg := take [.word "undefined"] v
    return (.resolve arg.isSome,← take [.rp,.semi] (arg.getD v))
  if let some v := start "throw" t then
    return (.raise,← take [.word "true",.semi] v)
  return (.idle,t)

def resource (t : Tokens) : Option (Response × Tokens) := do
  let t ← take [.word "var",.word "resource",.eq,.lc,.lb,.word "Symbol",.dot,
    .word "asyncDispose",.rb,.lp,.rp,.lc] t
  let t ← take [.lc,.word "then",.lp,.word "resolve",.rp,.lc] (← start "return" t)
  let (body,t) ← result t
  return (body,← take [.rc,.rc,.semi,.rc,.rc,.semi] t)

end Read

def parse (t : Tokens) : Option Program := do
  let (body,t) ← Read.resource (← UsingScope.Read.asyncHead t)
  let t ← AsyncFromSync.take [.lc] t
  let t ← AsyncFromSync.start "using" (← AsyncFromSync.start "await" t)
  let [] ← AsyncFromSync.take [.word "_",.eq,.word "resource",.semi,.rc,.rc,.rp,.semi] t | none
  return ⟨body⟩
end JsProof.Test262.UsingThen
