import Test262TemporalAccessorCheck
import Test262TemporalBrandRealm
import ObjectGlobalConstants

/-!
The namespace, constructor, from method and inherited accessor stay
reachable when the allocation of a new instance extends the world.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessor
open Objects Objects.Temporal
open Projection (Scalar)
open Objects.Temporal.Options (ascii)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key str)
open Values (Text Number)

open TemporalBuiltin (ValueSlot PrototypeSlot Resolved Paths resolved)
open IntrinsicOwn (HasSlot Reads)

structure Realm where
  root : ObjectId
  ctor : ObjectId
  proto : Family → ObjectId
  factory : ObjectId
  getter : ObjectId
  calls : IntrinsicType.Callability

variable {S : Type} {r : Realm} {s : Site} {w t : World S}

structure Live (r : Realm) (s : Site) (w : World S) : Prop where
  owner : ValueSlot w.heap r.root s.family.name r.ctor
  prototype : PrototypeSlot w.heap r.ctor (r.proto s.family)
  factory : ValueSlot w.heap r.ctor "from" r.factory
  field : HasSlot w.heap (r.proto s.family) (key s.field) (TemporalGetter.field r.getter)
  canConstruct : r.calls r.ctor = true
  canConvert : r.calls r.factory = true
  canRead : r.calls r.getter = true

theorem Live.later (h : Live r s w) (ext : w.extendsHeap t) : Live r s t :=
  ⟨TemporalBrand.keeps ext h.owner,TemporalBrand.keeps ext h.prototype,
   TemporalBrand.keeps ext h.factory,TemporalBrand.keeps ext h.field,
   h.canConstruct,h.canConvert,h.canRead⟩

def Lookup (strict : Bool) (r : Realm) (w : World S) : Source → Prop
  | .construct p => Resolved strict w.heap r.root r.ctor (.ctor p.family.name) ∧
      Reads w.heap r.ctor (key "prototype") (.object (r.proto p.family))
  | .fromISO f _ => Resolved strict w.heap r.root r.factory (.method f.name false "from")

theorem Live.lookup (h : Live r s w) (strict : Bool) (x : Source) (eq : x.family = s.family) :
    Lookup strict r w x := by
  cases x with
  | construct p =>
    change p.family = _ at eq
    simp only [Lookup]
    rw [eq]
    exact ⟨resolved _ (.ctor h.owner),HasSlot.read h.prototype⟩
  | fromISO f a =>
    change f = _ at eq
    cases eq
    exact resolved _ (.method h.owner h.factory)

namespace Example

def realm : Realm := ⟨0,1,fun _ => 2,3,4,fun i => i == 1 || i == 3 || i == 4⟩

def ctor : Object := (TemporalBuiltin.Example.owner 2).put (key "from")
  (.data (.object 3) true false true)

def proto (s : Site) := ({} : Object).put (key s.field) (TemporalGetter.field 4)

def world (s : Site) : World Unit :=
  ⟨⟨[TemporalBuiltin.Example.box s.family.name 1,ctor,proto s,{},{}],()⟩,
    fun _ => none,0⟩

theorem live (s : Site) : Live realm s (world s) := by
  refine ⟨⟨_,rfl,Object.own_put _ _ _⟩,⟨ctor,rfl,?_⟩,
    ⟨ctor,rfl,Object.own_put _ _ _⟩,⟨proto s,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl⟩
  unfold ctor
  rw [Object.own_put_other _ (by decide : key "prototype" ≠ key "from")]
  rfl

end Example

end JsProof.Test262.TemporalAccessor
