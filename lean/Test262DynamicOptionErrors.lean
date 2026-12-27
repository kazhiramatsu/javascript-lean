import Test262DynamicOptionSyntax

/-!
Both assert.throws and the handler's constructor observation use an ordinary inherited constructor. This projection preserves the constructor class of each fresh object. Identity between distinct errors is checked separately in the promise store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption
open Objects (Object)

inductive Category where
  | type | test
  deriving Repr, DecidableEq

def Category.prototype : Category → Nat
  | .type => 1
  | .test => 2

def Category.constructorId : Category → Nat
  | .type => 3
  | .test => 4

def constructorKey := Objects.Key.string (ascii "constructor")

def prototype (c : Category) : Object :=
  {properties := [(constructorKey,.data (.object c.constructorId) true false true)]}

def errorHeap (c : Category) : Heap :=
  ⟨[{prototype := some c.prototype},prototype .type,prototype .test,{},{},{}],[]⟩

def constructor (c : Category) : Option Nat := do
  let (.normal (.object id),_) ← read (errorHeap c) 0 constructorKey | none
  return id

def sameCtor (c expected : Category) : Bool :=
  decide (constructor c = some expected.constructorId)

theorem constructor_read (c : Category) :
    Objects.Get getter (errorHeap c) 0 constructorKey (.object 0) 2
      (.normal (.object c.constructorId),errorHeap c) := by
  cases c <;> exact Objects.get_iff.mpr rfl

theorem sameCtor_iff (c expected : Category) : sameCtor c expected = true ↔ c = expected := by
  cases c <;> cases expected <;> decide

end JsProof.Test262.DynamicOption
