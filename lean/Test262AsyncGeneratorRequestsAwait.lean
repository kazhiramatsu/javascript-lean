import Test262AsyncGeneratorRequestsRead

/-!
The initial counter check precedes the first next. The second counter check occurs after the first client await. Each selection records the actual identifier used at that site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests.Read
open Destructuring.Read (take)
open AsyncGeneratorQueue.Read (same endAssertion)

def counter (ts : Tokens) : Option (Values.Datum × Tokens) := do
  let (value,t) ← AsyncGen.scalar (← take [.word "yieldorder",.comma] (← same ts))
  return (value,← endAssertion t)

def selection (ts : Tokens) : Option (Selection × Tokens) := do
  let (ref,t) ← item (← take [.lp,.word "await"] (← same ts))
  let (value,t) ← AsyncGen.scalar (← take [.rp,.dot,.word "value",.comma] t)
  return (⟨ref,value⟩,← endAssertion t)

def waiting (ts : Tokens) : Option Program := do
  let (before,t) ← counter (← iterator (← deferred ts))
  let t ← AsyncGeneratorQueue.Read.sameLine (← take [.word "async"] (← submissions t))
  let (a,t) ← selection (← take [.word "function",.word "awaitnexts",.lp,.rp,.lc] t)
  let (after,t) ← counter t
  let (b,t) ← selection t
  let (c,t) ← selection t
  let t ← take [.rc,.word "asyncTest",.lp,.word "awaitnexts",.rp,.semi] t
  guard (← release t).isEmpty
  return .waiting before after ⟨a,b,c⟩

end JsProof.Test262.AsyncGeneratorRequests.Read
