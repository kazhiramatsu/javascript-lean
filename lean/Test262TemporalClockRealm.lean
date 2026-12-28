import Test262TemporalClockCompare
import Test262TemporalNow

/-!
The observed BigInt comes from the inherited epochNanoseconds getter
and the instant created between the two Date.now calls. All method
lookups see the same initial realm and preserve existing slots.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalClock
open Objects Objects.Temporal Objects.Temporal.Now
open Values (Number Text)
open GeneratorMeta (V key str ascii)

open TemporalNow (Realm)
open TemporalBuiltin (ValueSlot)
open IntrinsicOwn (HasSlot Reads)

structure Methods where
  date : ObjectId
  dateNow : ObjectId
  epochNs : ObjectId

structure Live (r : Realm) (m : Methods) {S : Type} (w : World S) : Prop where
  temporal : TemporalNow.Live r .instant w
  date : ValueSlot w.heap m.date "now" m.dateNow
  getter : HasSlot w.heap (r.proto .instant) (key "epochNanoseconds")
    (TemporalGetter.field m.epochNs)

variable {S : Type} {r : Realm} {m : Methods} {w t : World S} {i : ObjectId} {b : Now.Reading}

theorem Live.later (live : Live r m w) (ext : w.extendsHeap t) : Live r m t :=
  ⟨live.temporal.preserved ext,TemporalBrand.keeps ext live.date,TemporalBrand.keeps ext live.getter⟩

namespace Fixture
open TemporalNow.Fixture (prop realm)
def methods : Methods := ⟨8,9,10⟩
def world : World Unit :=
  ⟨⟨[{properties := [prop "Now" 1,prop "Instant" 4]},
      {properties := [prop "instant" 2,prop "timeZoneId" 3]},{},{},
      {properties := [(key "prototype",.data (.object 5) false false false)]},
      {properties := [(key "epochNanoseconds",TemporalGetter.field 10)]},{},{},
      {properties := [prop "now" 9]},{},{}],()⟩,fun _ => none,0⟩

theorem live : Live realm methods world :=
  ⟨⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,
    ⟨_,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,by intro f enabled;cases f <;> cases enabled⟩,
    ⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩
end Fixture

def primitive (w : World S) (i : ObjectId) (_ : List V) (heap : Heap S) : Option (Objects.Outcome S V) := do
  let some (.instant ns) := w.internal i | none
  return (.normal (.primitive (.big ns)),heap)

def Extracted (m : Methods) (t : World S) (i : ObjectId) (n : Int) :=
  TemporalGetter.registered "epochNanoseconds" (TemporalAPI.getters "Instant") = true ∧
  (∀ call : Calls S, call m.epochNs (.object i) [] t.heap = (.normal (.primitive (.big n)),t.heap) →
    Get call t.heap i (key "epochNanoseconds") (.object i) 2 (.normal (.primitive (.big n)),t.heap)) ∧
  enter t.slots (.require .instant) (.object i) [] t.heap (primitive t) =
    some (.normal (.primitive (.big n)),t.heap)

theorem extract (live : Live r m t) (made : Obtained w r.proto .instant b i t) :
    Extracted m t i b.ns := by
  refine ⟨by decide,?_,?_⟩
  · intro call hit
    obtain ⟨_,base,own⟩ := live.getter
    refine ⟨_,Search.parent made.prototype rfl rfl (.own base own),?_⟩
    rw [← hit]
    exact Objects.Read.getter
  · have brand : t.slots i .instant = true := made.2.2.2.2.2.1
    rw [accepted brand,primitive,made.2.2.2.2.1]
    rfl

end JsProof.Test262.TemporalClock
