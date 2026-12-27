import Test262AsyncYieldStarAccess

/-!
GetIterator obtains the async method first and falls back on null or undefined. The sync record is used by the adapter. The iterator record caches only next. Each return or throw obtains its current method with the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open Values (Datum)

structure Binding where
  asyncMode : Bool
  receiver : Nat
  next : Nat
  deriving Repr

def acquire (s : Setup) (h : Heap) (asyncMode : Bool) (fn : Val) : Option (Binding × Heap) := do
  let .object slot := fn | none
  let (.object id,t) ← call s h slot 0 [] | none
  let (.object next,u) ← read s t id (key "next") | none
  return (⟨asyncMode,id,next⟩,u)

def obtain (s : Setup) (h : Heap) : Option (Binding × Heap) := do
  let (fn,t) ← read s h 0 (iteratorKey true)
  match fn with
  | .primitive .null | .primitive .undef =>
    let (sync,u) ← read s t 0 (iteratorKey false)
    acquire s u false sync
  | value => acquire s t true value

def methodAt (s : Setup) (h : Heap) (b : Binding) (method : Method) :
    Option (Nat × Heap) := do
  if method == .next then return (b.next,h)
  let (.object fn,t) ← read s h b.receiver (key method.name) | none
  return (fn,t)

theorem next_cached (s : Setup) (h : Heap) (b : Binding) :
    methodAt s h b .next = some (b.next,h) := rfl

def invoke (s : Setup) (h : Heap) (b : Binding) (method : Method) (input : Datum) :
    Option (Nat × Heap) := do
  let (fn,t) ← methodAt s h b method
  let (.object id,u) ← call s t fn b.receiver [.primitive input] | none
  return (id,u)

def thenableJob (s : Setup) (h : Heap) (id fn index : Nat) : Option (Nat × Heap) := do
  let (_,t) ← call s h fn id (resolutionArgs index)
  let result ← claimed t.extra.resolved (30+index)
  let (.primitive .undef,u) ← read s t result (key "then") | none
  return (result,u)

end JsProof.Test262.AsyncYieldStar
