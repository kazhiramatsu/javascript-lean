import Test262TemporalReplicaObserve

/-!
Each direct or helper comparison uses the copied receiver or the original as indicated by the expression. Dispatch through the registered inherited getter and require the exact scalar and its Number representation. The helper also tests the copied object by walking its prototype chain.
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

def Read.Get (r : Realm) (z : World S) (i j : ObjectId) (f : Family) (q : Read) :=
  q.value.Exact ∧ TemporalAccessor.Obtained (r.forKey q.field) ⟨f,q.field⟩ z
    (if q.original then i else j) q.value

inductive Inspected (r : Realm) (z : World S) (i j : ObjectId) (f : Family) : List Read → Prop where
  | nil : Inspected r z i j f []
  | cons {q : Read} {qs : List Read} : q.Get r z i j f →
      Inspected r z i j f qs → Inspected r z i j f (q::qs)

theorem property {q : Read} (h : Live r v.family z) (ok : q.ok v = true)
    (first : World.Created a r.proto v i z) (second : World.Created b r.proto v j z) :
    q.Get r z i j v.family := by
  simp only [Read.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨listed,safe⟩,value⟩ := ok
  have live := h.getter (TemporalGetter.member listed)
  refine ⟨Scalar.exact safe,?_⟩
  cases flag : q.original with
  | false => exact TemporalAccessor.obtained live second rfl value
  | true => exact TemporalAccessor.obtained live first rfl value

theorem inspected {qs : List Read} (h : Live r v.family z)
    (first : World.Created a r.proto v i z) (second : World.Created b r.proto v j z)
    (ok : qs.all (Read.ok v) = true) : Inspected r z i j v.family qs := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .cons (property h ok.1 first second) (ih ok.2)

structure Compared (r : Realm) (z : World S) (i j : ObjectId) (v : Payload) (x : Expect) : Prop where
  different : i ≠ j
  instanceOf : x.usesHelper = true → Target.Instance z.heap r.ctor j
  obtained : Inspected r z i j v.family (observations v.family x)
  exact : Matches v x

theorem compared {x} (h : Live r v.family z)
    (first : World.Created a r.proto v i z) (second : World.Created b r.proto v j z)
    (fresh : i ≠ j) (ok : verify v x = true) :
    Compared r z i j v x := by
  obtain ⟨agrees,all⟩ := verifiedFields ok
  refine ⟨fresh,?_,inspected h first second all,agrees⟩
  intro _
  exact Target.instance_of (IntrinsicOwn.HasSlot.read h.prototype _)
    (.found (Target.parentOf second.2.2.1 rfl))

end JsProof.Test262.TemporalReplica
