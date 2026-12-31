import Test262TemporalInstantInputRealm

/-!
All three entry points and all three exception constructors inhabit the same witness. Both getter descriptors are present before any allocation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalBuiltin (ValueSlot Resolved resolved)
open IntrinsicOwn (HasSlot Reads)
open TemporalAccessor (Obtained)

namespace Example

def err : Fault → ObjectId
  | .type => 8 | .range => 10 | .syntax => 12

def realm : Realm :=
  ⟨⟨0,1,fun _ => 2,3,4,fun i => decide (i = 1 ∨ (3 ≤ i ∧ i ≤ 8) ∨ i = 10 ∨ i = 12)⟩,
   5,6,7,err,fun k => err k + 1⟩

def data (i : ObjectId) := Descriptor.data (.object i) true false true

def ctor : Object :=
  (((({} : Object).put (key "prototype") (.data (.object 2) false false false)).put
    (key "from") (data 3)).put (key "fromEpochMilliseconds") (data 6)).put
      (key "fromEpochNanoseconds") (data 7)

def proto : Object :=
  (({} : Object).put (key "epochNanoseconds") (TemporalGetter.field 4)).put
    (key "epochMilliseconds") (TemporalGetter.field 5)

def kind (i : ObjectId) := ({} : Object).put (key "constructor") (data i)

def root := ({} : Object).put (key "Instant") (data 1)

def world : World Unit :=
  ⟨⟨[root,ctor,proto,{},{},{},{},{},{},kind 8,{},kind 10,{},kind 12],()⟩,
    fun _ => none,0⟩

theorem live : Live realm world := by
  have owner : ValueSlot world.heap 0 "Instant" 1 := ⟨root,rfl,rfl⟩
  have prototype : TemporalBuiltin.PrototypeSlot world.heap 1 2 := ⟨ctor,rfl,rfl⟩
  have factory : ValueSlot world.heap 1 "from" 3 := ⟨ctor,rfl,rfl⟩
  refine ⟨⟨owner,prototype,factory,⟨proto,rfl,rfl⟩,rfl,rfl,rfl⟩,
    ⟨owner,prototype,factory,⟨proto,rfl,rfl⟩,rfl,rfl,rfl⟩,
    ⟨ctor,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,⟨rfl,rfl⟩,?_,?_,by decide⟩
  · intro k
    cases k with
    | type => exact ⟨kind 8,rfl,rfl⟩
    | «syntax» => exact ⟨kind 12,rfl,rfl⟩
    | range => exact ⟨kind 10,rfl,rfl⟩
  · intro a b
    cases a <;> cases b <;> decide

end Example

end JsProof.Test262.TemporalInstantInput
