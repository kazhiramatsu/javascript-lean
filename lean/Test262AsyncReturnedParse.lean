import Test262AsyncReturnedRead

/-!
The call argument and each observed scalar remain separate. A promise rejection propagates past the first two handlers and reaches the same final $DONE entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Destructuring.Read (take)
open Read (sameLine)

def Read.actual (ts : Tokens) : Option (Option Values.Datum × Tokens) := do
  if let some t := take [.rp] ts then return (none,t)
  let (value,t) ← AsyncGen.scalar ts
  return (some value,← take [.rp] t)

def Read.comparison (name : String) (ts : Tokens) : Option (Values.Datum × Tokens) := do
  let (v,t) ← AsyncGen.scalar (← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts)
  return (v,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "let",.word "count",.eq,.number 0,.semi] ts
  let ((head,bound,code),t) ← Read.head t
  let (arg,t) ← Read.actual (← take [.word "asyncFn",.lp] t)
  let t ← sameLine .arrow (← take [.dot,.word "then",.lp,.word "retFn"] t)
  let t ← sameLine .increment (← take [.lc,.word "count"] t)
  let t ← sameLine (.word "retFn") (← take [.semi,.word "return"] t)
  let t ← sameLine .arrow (← take [.lp,.rp,.semi,.rc,.rp,.dot,.word "then",.lp,.word "result"] t)
  let (expected,t) ← Read.comparison "result" (← take [.lc] t)
  let (count,t) ← Read.comparison "count" t
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
    | none
  return ⟨head,bound,code,arg,expected,count⟩

end JsProof.Test262.AsyncReturned
