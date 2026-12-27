import Test262AsyncGeneratorGetterRead

/-!
The ordinary promise blocking receives its resolver in the constructor. The final unblock call is outside the callback. Its effect can therefore trigger the await that allows the generator to finish.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter.Read
open Destructuring.Read (take)

def completed (ts : Tokens) : Option Program := do
  let t ← take [.word "let",.word "unblock",.semi,.word "let",.word "blocking",.eq,
    .word "new",.word "Promise",.lp,.word "resolve"] ts
  let t ← take [.word "unblock",.eq,.word "resolve",.semi,.rc,.rp,.semi,
    .word "let",.word "unblocked",.eq,.word "false",.semi] (← arrow t)
  let t ← take [.word "await",.word "blocking",.semi,.word "unblocked",.eq,
    .word "true",.semi,.rc,.semi] (← generator t)
  let (source,t) ← poison (← iterator t)
  let t ← take [.word "it",.dot,.word "next",.lp,.rp,.dot,.word "then",.lp,
    .word "function",.lp,.word "result",.rp,.lc] t
  let (first,t) ← fields "result" t
  let (expected,t) ← reject true t
  let [] ← take [.rc,.rp,.semi,.word "unblock",.lp,.rp,.semi] t | none
  return ⟨source,.completed first,expected⟩

end JsProof.Test262.AsyncGeneratorGetter.Read
