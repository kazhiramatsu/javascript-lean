import Test262RegExpFactoryCall
import ObjectArrayLiteralStep
import NumberOrder

/-! Array literal evaluation and the first initializer in a
for-var loop. The array uses the realm's Array.prototype at ID 1. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFactory
open Objects
open Values (Number)
open StringFlags (Realm)
open StringScripts (getter)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpBirth (place_frame)

def number (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))
def emptyArray := Arrays.build (some 1) 0 []

def beginLoop (p : Program) (r : Realm) : Option (ObjectId × Realm) := do
  let (i,h) := r.heap.allocate emptyArray
  if i ≠ globalId then
    let t ← GlobalVar.place globalId h (key p.array) (.object i)
    let u ← GlobalVar.place globalId t (key p.counter) (number 0)
    return (i,{r with heap := u})
  else none

structure Begun (p : Program) (r : Realm) (i : ObjectId) (u : Realm) : Prop where
  empty : Arrays.literal (some 1) [] = some emptyArray
  fresh : r.heap.node i = none
  different : i ≠ globalId
  array : u.heap.node i = some emptyArray
  bindings : r.scope = u.scope ∧ ∃ h t, r.heap.allocate emptyArray = (i,h) ∧
    (∀ strict, GlobalVar.Placed globalId getter strict h (key p.array) (.object i) t) ∧
    ∀ strict, GlobalVar.Placed globalId getter strict t (key p.counter) (number 0) u.heap

theorem begun (ok : beginLoop p r = some (i,u)) : Begun p r i u := by
  unfold beginLoop at ok
  dsimp only at ok
  split at ok
  next ne =>
    obtain ⟨t,a,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,b,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨rfl,r.heap.allocate_fresh _,ne,
      (place_frame b ne).trans ((place_frame a ne).trans (r.heap.node_allocate _)),
      rfl,_,t,rfl,GlobalVar.placed getter a,GlobalVar.placed getter b⟩
  next => cases ok

end JsProof.Test262.RegExpFactory
