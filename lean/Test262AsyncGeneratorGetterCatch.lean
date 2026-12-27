import Test262AsyncGeneratorGetterRead

/-!
Both return statements remain in the syntax tree. Normal resumption would use the first. The tested return injects an abrupt completion into yield, skips that expression and reaches the catch binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter.Read
open Destructuring.Read (take)
open AsyncGeneratorQueue.Read (sameLine keyword)

def yielding (ts : Tokens) : Option Program := do
  let t ← generator (← take [.word "let",.word "caughtErr",.semi] ts)
  let t ← take [.word "try",.lc,.word "yield",.semi] t
  let (skipped,t) ← keyword "return" t
  let t ← take [.rc,.word "catch",.lp,.word "err",.rp,.lc,.word "caughtErr",.eq,
    .word "err",.semi] t
  let (replacement,t) ← keyword "return" t
  let (source,t) ← poison (← take [.rc,.rc,.semi] t)
  let t ← take [.word "it",.dot,.word "next",.lp,.rp,.dot,.word "then",.lp,.lp,.rp]
    (← iterator t)
  let t ← sameLine (← take [.word "return"] (← arrow t))
  let t ← take [.semi,.rc,.rp,.dot,.word "then",.lp,.word "ret"] (← method t)
  let (expected,t) ← message "caughtErr" (← arrow t)
  let (last,t) ← fields "ret" t
  let [] ← done (← take [.rc,.rp] t) | none
  return ⟨source,.yielding skipped replacement last,expected⟩

end JsProof.Test262.AsyncGeneratorGetter.Read
