import Test262ArgumentsMethods
import Test262FunctionResolutionParse

/-!
One observed writable data index and its parameter binding. Slots 0–4 designate the clean Object prototype, the arguments object, the observed callee, %ThrowTypeError% and the array values method. Only argument indices and length participate in ordinary Get and Set. The extra function descriptors supply identities only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallArguments
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open Objects.Assign (indexKey lengthKey)
open Objects.Arguments (Binding visible size)
open ArgumentScripts (withMethods calleeDescriptor calleeKey)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter)

abbrev Store := Heap Unit

def inaccessible : Calls Unit := fun _ _ _ h => (.typeError,h)

def bag (unmapped : Bool) (xs : List V) :=
  withMethods unmapped (visible 0 xs) (if unmapped then 3 else 2) 4

def make (unmapped : Bool) (xs : List V) : Store :=
  ⟨[{},bag unmapped xs,fn 0 "__func" 1,fn 0 "" 0,fn 0 "values" 0],()⟩

theorem callee (unmapped : Bool) (xs : List V) :
    (bag unmapped xs).own calleeKey =
    some (calleeDescriptor unmapped (if unmapped then 3 else 2)) :=
  ArgumentScripts.own_callee ..

theorem iterator (unmapped : Bool) (xs : List V) :
    (bag unmapped xs).own (.symbol 0) = some (.data (.object 4) true false true) :=
  ArgumentScripts.own_iterator ..

theorem count_own (unmapped : Bool) (xs : List V) :
    (bag unmapped xs).own lengthKey = some (size xs.length) := by
  rw [bag,ArgumentScripts.own_other (by decide) (by decide)]
  exact Objects.Arguments.initial_length _ _

def readKey (h : Store) (k : Objects.Key) : Option V := do
  let (.normal v,_) ← Objects.get inaccessible h 1 k (.object 1) 2 | none
  pure v

def count (h : Store) := readKey h lengthKey

def readAt (h : Store) (i : Nat) := readKey h (indexKey i)

def sync (b : Binding) (h : Store) : Option Binding := do
  let obj ← h.node 1
  pure (b.sync (obj.own (indexKey 0)))

structure State where
  heap : Store
  param : Binding

def start (strict : Bool) (v : V) : State := ⟨make strict [v],⟨v,!strict⟩⟩

/-- A parameter write materializes the writable mapped descriptor. -/
def assign (s : State) (v : V) : Option State := do
  if s.param.linked then
    let o ← s.heap.node 1
    let .data _ true e c ← o.own (indexKey 0) | none
    pure ⟨s.heap.setNode 1 (o.put (indexKey 0) (.data v true e c)),⟨v,true⟩⟩
  else pure ⟨s.heap,⟨v,false⟩⟩

def erase (s : State) : Option (Bool × State) := do
  let (.normal ok,h) ← Objects.Deletion.remove s.heap 1 (indexKey 0) | none
  if ok then pure (true,⟨h,← sync s.param h⟩) else pure (false,s)

def recreate (s : State) (v : V) : Option State := do
  let (.normal true,h) ← Objects.set inaccessible s.heap 1 (indexKey 0) v (.object 1) 2 | none
  pure ⟨h,← sync s.param h⟩

theorem entry (strict : Bool) (v : V) :
    readAt (start strict v).heap 0 = some v ∧
    (start strict v).param.linked = !strict := by
  cases strict <;> exact ⟨rfl,rfl⟩

theorem parameter_write (strict : Bool) (v w : V) :
    ∃ s, assign (start strict v) w = some s ∧ s.param = ⟨w,!strict⟩ ∧
      readAt s.heap 0 = some (if strict then v else w) ∧ count s.heap = some (num 1) := by
  cases strict <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.CallArguments
