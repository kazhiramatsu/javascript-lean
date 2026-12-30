import Test262SmPromiseMetaRealm

/-!
Get and HasProperty inspect the very same descriptor snapshot. A missing setter still creates an own data property named set, with value undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseMeta
open Objects
open GeneratorMeta (V flag key num str hidden fn functionProto objectProto link)
open PromiseSurface (ctor proto getter access speciesDescriptor speciesKey prototypeObject)

open IntrinsicOwn (Part Fresh getOwnDescriptor contents Reads)

structure FieldRead (t : Heap Unit) (j : ObjectId) (f : Part) (v : V) : Prop where
  present : Search t j f.key 1 (some ⟨j, .fresh v⟩)
  read : Reads t j f.key v

theorem field {t : Heap Unit} {j f v} (fresh : Fresh world.heap t objectProto j speciesDescriptor)
    (hit : contents speciesDescriptor f = some v) : FieldRead t j f v := by
  refine ⟨.own fresh.result ?_,fresh.read hit⟩
  rw [IntrinsicOwn.materialized,hit]
  rfl

structure Observation (j : ObjectId) (t : Heap Unit) : Prop where
  value : Get access world.heap ctor speciesKey (.object ctor) 1 (.normal (.object ctor),world.heap)
  descriptor : getOwnDescriptor world.heap ctor objectProto speciesKey = some (.normal (.object j),t)
  fresh : Fresh world.heap t objectProto j speciesDescriptor
  get : FieldRead t j .getter (.object getter)
  callable : (world.role getter).callable = true
  typeName : world.typeof (.object getter) = "function"
  set : FieldRead t j .setter .undef

theorem observe : ∃ j t, Observation j t := by
  obtain ⟨j,t,got,fresh⟩ := IntrinsicOwn.returned anchors.1 anchors.2.2.2.2.1 objectProto
  exact ⟨j,t,species _,got,fresh,field fresh rfl,anchors.2.2.2.2.2.1,anchors.2.2.2.2.2.2,field fresh rfl⟩

inductive Program where
  | keys (ctorLength protoLength : Nat)
  | descriptor (hasGet : Bool) (getterType : Values.Text) (hasSet expectedUndef : Bool)
  deriving Lean.ToExpr

def approved : Program → Bool
  | .keys n m => Nat.beq n 0 && Nat.beq m 0
  | .descriptor g f s u => g && Values.Text.equal f (GeneratorMeta.ascii "function") && s && u

inductive Runs : Program → Prop where
  | keys : EmptyKeys world.heap ctor j t →
      Get access t ctor (key "prototype") (.object ctor) 1 (.normal (.object proto),t) →
      EmptyKeys t proto k u → j ≠ k → Runs (.keys 0 0)
  | descriptor : Observation j t →
      Runs (.descriptor true (GeneratorMeta.ascii "function") true true)

theorem approved_iff : approved p = true ↔ Runs p := by
  constructor
  · cases p with
    | keys n m =>
      rw [approved,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq]
      rintro ⟨rfl,rfl⟩
      obtain ⟨_,_,_,_,first,read,second,unique⟩ := both_lists
      exact .keys first read second unique
    | descriptor g f s u =>
      rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Values.Text.equal_iff]
      rintro ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
      obtain ⟨_,_,out⟩ := observe
      exact .descriptor out
  · intro run
    exact Runs.rec (fun _ _ _ _ => rfl) (fun _ => rfl) run

end JsProof.Test262.SmPromiseMeta
