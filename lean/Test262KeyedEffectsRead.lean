import Test262KeyedEffectsMutationRead

/-!
Each counter case checks both next and return and an explicit reset.
The internal argument data determines its size. Full token consumption
is mandatory for all three source forms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take)
open KeyedCombine.Read (array flagValue)

def increment (name : String) (t : Tokens) : Option Tokens := do
  let t ← KeyedScan.postfixInc (← take [.word "this",.dot,.word name] t)
  take [.semi] t

def counter (name : String) : Reader Nat := fun t => do
  let (n,t) ← nat (← take [.word "assert",.dot,.word "sameValue",.lp,.word "iter",.dot,
    .word name,.comma] t)
  return (n,← take [.rp,.semi] t)

def challenge : Reader Exercise := fun t => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "new",.word "Set",.lp] t
  let (vs,t) ← array t
  let (op,t) ← KeyedScan.operation (← take [.rp,.dot] t)
  let (b,t) ← flagValue (← take [.lp,.word "setlike",.rp,.comma] t)
  let (n,t) ← counter "nextCalls" (← take [.rp,.semi] t)
  let (r,t) ← counter "returnCalls" t
  let t ← take [.word "iter",.dot,.word "nextCalls",.eq,.word "iter",.dot,
    .word "returnCalls",.eq,.decimal 0,.semi] t
  return (⟨vs,op,.bool b,.counts n r⟩,t)

def closing (t : Tokens) : Option Program := do
  let t ← take [.word "const",.word "iter",.eq,.lc,.word "a",.colon] t
  let (vs,t) ← array t
  let t ← take [.comma,.word "nextCalls",.colon,.decimal 0,.comma,
    .word "returnCalls",.colon,.decimal 0,.comma,.word "next",.lp,.rp,.lc] t
  let t ← take [.word "const",.word "done",.eq,.word "this",.dot,.word "nextCalls",
    .word ">=",.word "this",.dot,.word "a",.dot,.word "length",.semi] t
  let t ← take [.word "const",.word "value",.eq,.word "this",.dot,.word "a",.lb,
    .word "this",.dot,.word "nextCalls",.rb,.semi] t
  let t ← increment "nextCalls" t
  let t ← take [.word "return",.lc,.word "done",.comma,.word "value",.rc,.semi,
    .rc,.comma,.word "return",.lp,.rp,.lc] t
  let t ← increment "returnCalls" t
  let t ← take [.word "return",.word "this",.semi,.rc,.comma,.rc,.semi] t
  let t ← take [.word "const",.word "setlike",.eq,.lc,.word "size",.colon,
    .word "iter",.dot,.word "a",.dot,.word "length",.comma] t
  let t ← take [.word "has",.lp,.word "v",.rp,.lc,.word "return",.word "iter",.dot,
    .word "a",.dot,.word "includes",.lp,.word "v",.rp,.semi,.rc,.comma] t
  let t ← take [.word "keys",.lp,.rp,.lc,.word "return",.word "iter",.semi,
    .rc,.comma,.rc,.semi] t
  let body ← many challenge 16 t
  guard (!body.isEmpty)
  return ⟨{count := .ofNat vs.length,has := {fallback := .includes vs},feed := .counting vs},body⟩

end Read

def parse (t : Tokens) : Option Program :=
  Read.ordered t <|> Read.closing t <|> Read.mutation t
end JsProof.Test262.KeyedEffects
