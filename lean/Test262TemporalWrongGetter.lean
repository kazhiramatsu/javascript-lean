import Test262TemporalWrongAccess

/-!
A read of the first accessor on Temporal.X.prototype uses that
prototype as its receiver. The slot check rejects it for every possible
implementation of the remainder of the getter. The lookup of calendar
on date-like prototypes has already produced undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}
variable {g : ObjectId}

def descriptor (fn : ObjectId) := Descriptor.accessor (some fn) none false true

structure Prototype (w : World S) (t : Target) (j g : ObjectId) : Prop where
  slot : w.internal j = none
  prefixMissing : ∀ k, k ∈ leading t → Absent w j k
  getter : HasSlot w.heap j (first t).key (descriptor g)

theorem Prototype.later (h : Prototype w t j g) (ext : w.extendsHeap z) :
    Prototype z t j g := by
  obtain ⟨_,hit,_⟩ := h.getter
  exact ⟨(ext.2 _ _ hit).2.trans h.slot,
    fun k p => (h.prefixMissing k p).later ext,TemporalBrand.keeps ext h.getter⟩

abbrev Continue (S : Type) := ObjectId → List V → Heap S → Outcome S V

def handle (w : World S) (t : Target) (g : ObjectId) (other : Calls S) (k : Continue S) :
    Calls S := fun fn self args heap =>
  if fn = g then
    (Temporal.enter w.slots (.require (owner t)) self args heap
      (fun id xs h => some (k id xs h))).getD (.typeError,heap)
  else other fn self args heap

def AccessorFailure (w : World S) (t : Target) (j g : ObjectId) :=
  w.internal j = none ∧ Reads w j (leading t) ∧
    (∃ rest, order t = leading t ++ first t :: rest) ∧
    ∀ other k, Get (handle w t g other k) w.heap j (first t).key (.object j) 1 (.typeError,w.heap)

theorem throws (h : Prototype w t j g) : AccessorFailure w t j g := by
  refine ⟨h.slot,reads _ h.prefixMissing,first_field t,?_⟩
  intro other k
  obtain ⟨o,node,own⟩ := h.getter
  have gate : Gate.allows w.slots (.object j) (.require (owner t)) = false := by
    change w.slots j (owner t) = false
    rw [World.slots,h.slot]
  have result : handle w t g other k g (.object j) [] w.heap = (.typeError,w.heap) := by
    rw [handle,ite_eq_left rfl,Temporal.rejected gate]
    rfl
  exact ⟨_,Search.own node own,result ▸ Objects.Read.getter⟩

structure Library (w : World S) (r : Realm) (t : Target) (ctor g : ObjectId) : Prop where
  clean : TemporalTypes.Clean r w
  binding : TemporalBuiltin.ValueSlot w.heap r.root (owner t).name ctor
  path : TemporalBuiltin.PrototypeSlot w.heap ctor (r.prototype (owner t))
  function : Blank w ctor
  prototype : Prototype w t (r.prototype (owner t)) g
  callable : r.calls ctor = true ∧ r.calls g = true

theorem Library.later (h : Library w r t i g) (ext : w.extendsHeap z) :
    Library z r t i g :=
  ⟨h.clean.preserved ext,TemporalBrand.keeps ext h.binding,TemporalBrand.keeps ext h.path,
    h.function.later ext,h.prototype.later ext,h.callable⟩

end JsProof.Test262.TemporalWrong
