import Test262DateArgumentBypassRun
import Test262DateArgumentThrowRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateArgumentBypass
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take)

abbrev lexAll := DateCoercion.lexAll

def poison (x : String) (ts : Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word x] ts
  DateArgumentThrow.getterTail t

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← DateCoercion.target ts
  let (d,t) ← DateCoercion.binding (x::DateCoercion.reserved) t
  let t ← take [.eq,.word "new",.word "Date",.lp,.rp,.semi] t
  let t ← poison d (← poison x t)
  let t ← take [.word "Date",.lp,.word x,.rp,.semi] t
  let t ← take [.semi] (← DateCoercion.call d t)
  return ⟨← DateArgumentThrow.assertion x t⟩

end JsProof.Test262.DateArgumentBypass
