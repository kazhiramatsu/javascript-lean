import Test262TemporalReplicaReference
import Test262TemporalAccessor
import ObjectTemporalTargetInstance
import ObjectTemporalConstrainOptions

/-!
One namespace and one prototype carry the factory and all registered accessors for the selected family. Each descriptor dispatches to the getter indexed by its property key. The witness has this complete set before either value is created.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalReplica
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalHelpers (Helper)
open Projection (Scalar)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t z : World S} {f : Family} {i j : ObjectId} {v : Payload}

def fields (f : Family) := TemporalAPI.getters f.name

structure Realm where
  root : ObjectId
  ctor : ObjectId
  proto : Family → ObjectId
  factory : ObjectId
  getter : Key → ObjectId
  calls : IntrinsicType.Callability

def Realm.forKey (r : Realm) (k : String) : TemporalAccessor.Realm :=
  ⟨r.root,r.ctor,r.proto,r.factory,r.getter (key k),r.calls⟩

variable {r : Realm}

structure Live (r : Realm) (f : Family) (w : World S) : Prop where
  owner : ValueSlot w.heap r.root f.name r.ctor
  prototype : PrototypeSlot w.heap r.ctor (r.proto f)
  factory : ValueSlot w.heap r.ctor "from" r.factory
  field : ∀ k, k ∈ fields f → HasSlot w.heap (r.proto f) (key k)
    (TemporalGetter.field (r.getter (key k)))
  canConstruct : r.calls r.ctor = true
  canConvert : r.calls r.factory = true
  canRead : ∀ k, k ∈ fields f → r.calls (r.getter (key k)) = true

theorem Live.later (h : Live r f w) (ext : w.extendsHeap t) : Live r f t :=
  ⟨TemporalBrand.keeps ext h.owner,TemporalBrand.keeps ext h.prototype,
   TemporalBrand.keeps ext h.factory,fun k m => TemporalBrand.keeps ext (h.field k m),
   h.canConstruct,h.canConvert,h.canRead⟩

theorem Live.getter (h : Live r f w) (m : k ∈ fields f) :
    TemporalAccessor.Live (r.forKey k) ⟨f,k⟩ w :=
  ⟨h.owner,h.prototype,h.factory,h.field _ m,h.canConstruct,h.canConvert,h.canRead _ m⟩

def owner (f : Family) : Object := ({} : Object).put (key f.name) (.data (.object 1) true false true)
def ctor : Object :=
  (({} : Object).put (key "prototype") (.data (.object 2) false false false)).put
    (key "from") (.data (.object 3) true false true)

def getId (f : Family) (k : Key) := 4 + ((fields f).map key).idxOf k

def install (f : Family) : List String → Object
  | [] => {}
  | k::ks => (install f ks).put (key k) (TemporalGetter.field (getId f (key k)))

theorem installed {k : String} {ks : List String} (h : k ∈ ks) :
    (install f ks).own (key k) = some (TemporalGetter.field (getId f (key k))) := by
  induction ks with
  | nil => cases h
  | cons a ks ih =>
    rw [install]
    by_cases same : key k = key a
    · rw [same,Object.own_put]
    · rw [Object.own_put_other _ same]
      apply ih
      cases h with
      | head => contradiction
      | tail _ m => exact m

def realm (f : Family) : Realm :=
  ⟨0,1,fun _ => 2,3,getId f,fun i => decide (i = 1 ∨ 3 ≤ i)⟩

def world (f : Family) : World Unit :=
  ⟨⟨[owner f,ctor,install f (fields f),{}] ++ List.replicate (fields f).length ({} : Object),()⟩,
    fun _ => none,0⟩

theorem ready (f : Family) : Live (realm f) f (world f) := by
  refine ⟨⟨owner f,rfl,Object.own_put _ _ _⟩,⟨ctor,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,
    fun k m => ⟨install f (fields f),rfl,installed m⟩,rfl,rfl,?_⟩
  intro k _
  exact decide_eq_true (.inr (Nat.le_trans (by decide : 3 ≤ 4) (Nat.le_add_right _ _)))

end JsProof.Test262.TemporalReplica
