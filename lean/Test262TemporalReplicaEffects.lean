import Test262TemporalReplicaRealm

/-!
On a same-family branded input the from method copies the slots. Temporal types that take options first materialize a null-prototype empty object. Follow its ordered missing-property reads, including disambiguation and offset for ZonedDateTime. The source survives both allocations.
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
variable {r : Realm} {a b : World S} {strict : Bool}

def optionKeys : Family → List Options.Field
  | .instant | .duration => []
  | .zonedDateTime => Constrain.keys true
  | _ => Constrain.keys false

inductive Reads (w : World S) (i : ObjectId) : List Options.Field → Prop where
  | nil : Reads w i []
  | cons {k ks} : (∀ call, Get call w.heap i (Constrain.key k) (.object i) 1
      (.normal .undef,w.heap)) → Reads w i ks → Reads w i (k::ks)

theorem reads (h : w.heap.node i = some ({} : Object)) (ks : List Options.Field) :
    Reads w i ks := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih => exact .cons (fun _ => ⟨_,.missing h rfl rfl,.absent⟩) ih

inductive OptionsRead (f : Family) (w : World S) : World S → Prop where
  | skip : optionKeys f = [] → OptionsRead f w w
  | empty {i : ObjectId} : optionKeys f ≠ [] →
    Options.parameter .optional .undef = .normal .empty →
    w.heap.node i = none →
    (w.push {} none).heap.node i = some {} →
    (w.push {} none).internal i = none →
    Reads (w.push {} none) i (optionKeys f) →
    OptionsRead f w (w.push {} none)

theorem options (f : Family) (w : World S) :
    ∃ t, OptionsRead f w t ∧ w.extendsHeap t := by
  by_cases empty : optionKeys f = []
  · exact ⟨w,.skip empty,w.unchanged⟩
  obtain ⟨miss,node,slot,ext⟩ := World.push_state w {} none
  exact ⟨_,.empty empty rfl miss node slot (reads node _),ext⟩

theorem stable (made : World.Created w r.proto v i t) (ext : t.extendsHeap z) :
    World.Created w r.proto v i z := by
  obtain ⟨valid,fresh,node,slot,_,_,wt⟩ := made
  obtain ⟨still,eq⟩ := ext.2 i _ node
  have same := eq.trans slot
  refine ⟨valid,fresh,still,same,?_,?_,World.append wt ext⟩
  · rw [World.slots,same]
    exact decide_eq_true rfl
  · intro other different
    rw [World.slots,same]
    exact decide_eq_false (Ne.symm different)

def duplicate (r : Realm) (f : Family) (w : World S) (i : ObjectId) :
    Option (ObjectId × World S) := do
  guard (w.slots i f)
  let data ← w.internal i
  w.create r.proto data

structure Duplicate (r : Realm) (f : Family) (w : World S) (i : ObjectId)
    (v : Payload) (j : ObjectId) (t z : World S) : Prop where
  input : w.internal i = some v
  brand : w.slots i f = true
  options : OptionsRead f w t
  copy : duplicate r f t i = some (j,z)
  fresh : i ≠ j
  made : World.Created t r.proto v j z
  same : z.internal i = z.internal j

theorem copied (h : World.Created a r.proto v i w) (eq : v.family = f) :
    ∃ j t z, Duplicate r f w i v j t z ∧ w.extendsHeap z := by
  cases eq
  obtain ⟨t,opts,ext⟩ := options v.family w
  have kept := stable h ext
  obtain ⟨j,z,create,made⟩ := World.created t r.proto h.1
  have pres := World.append ext made.2.2.2.2.2.2
  have final := stable h pres
  refine ⟨j,t,z,⟨h.2.2.2.1,h.2.2.2.2.1,opts,?_,?_,made,
    final.2.2.2.1.trans made.2.2.2.1.symm⟩,pres⟩
  · rw [duplicate,kept.2.2.2.2.1,kept.2.2.2.1]
    exact create
  · intro same
    cases same
    have miss := made.2.1
    rw [kept.2.2.1] at miss
    cases miss

end JsProof.Test262.TemporalReplica
