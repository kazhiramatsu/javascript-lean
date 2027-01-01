import FlowIntrinsicRead

/-!
Object.getOwnPropertyDescriptor for an existing slot first reads the
descriptor, then allocates an independent ordinary object. Its four fields
retain their specified creation order. No value read on the subject and
no getter call participates in this operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicPlans
open Objects IntrinsicOwn
open GeneratorMeta (V key flag ascii)
open Flow (Runs)
variable {S A B : Type} {h t u : Heap S} {i j gl proto : ObjectId}
  {k : Key} {v x : V} {o : Object} {d : Descriptor} {b : Bool}
  {p : IntrinsicOwn.Program} {site : Address} {a : Assertion}
  {callable : ObjectId → Prop} {xs ys : List Assertion}
variable {sys : Machine S}

def allocate (proto : ObjectId) (d : Descriptor) : Code S ObjectId :=
  .action (fun h => some (h.allocate (materialize proto d))) "descriptor allocation failed"

theorem allocate_iff : Runs sys (allocate proto d) h j t ↔
    h.allocate (materialize proto d) = (j,t) := by
  rw [allocate,Runs.action_iff,Option.some.injEq]

def snapshot (i proto : ObjectId) (k : Key) : Code S ObjectId :=
  (descriptor i k).bind (allocate proto)

theorem snapshot_iff : Runs sys (snapshot i proto k) h j t ↔
    getOwnDescriptor h i proto k = some (.normal (.object j),t) := by
  rw [snapshot,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,test,made⟩
    obtain ⟨⟨o,node,slot⟩,rfl⟩ := descriptor_iff.mp test
    rw [getOwnDescriptor,node]
    change some (fromDescriptor h proto (o.own k)) = _
    rw [slot,fromDescriptor,allocate_iff.mp made]
  · intro ran
    cases node : h.node i with
    | none => rw [getOwnDescriptor,node] at ran; cases ran
    | some obj =>
      rw [getOwnDescriptor,node] at ran
      change some (fromDescriptor h proto (obj.own k)) = _ at ran
      cases hit : obj.own k with
      | none => rw [hit] at ran; cases ran
      | some d =>
        rw [hit,fromDescriptor] at ran
        cases eq : h.allocate (materialize proto d) with
        | mk a u =>
          rw [eq] at ran
          cases ran
          exact ⟨d,h,descriptor_iff.mpr ⟨⟨_,node,hit⟩,rfl⟩,allocate_iff.mpr eq⟩

theorem fresh (slot : HasSlot h i k d) (yes : Runs sys (snapshot i proto k) h j t) :
    Fresh h t proto j d ∧ j ≠ i ∧ HasSlot t i k d := by
  obtain ⟨o,node,hit⟩ := slot
  obtain ⟨a,u,run,alloc⟩ := returned node hit proto
  cases Option.some.inj (run.symm.trans (snapshot_iff.mp yes))
  exact ⟨alloc,alloc.distinct node,⟨o,alloc.preserves node,hit⟩⟩

theorem fields (slot : HasSlot h i k d) (yes : Trace (snapshot i proto k) h j t) :
    ∃ obj, t.node j = some obj ∧ obj.creationOrder = (order d).map Part.key ∧
      (∀ f, obj.own f.key = (contents d f).map Descriptor.fresh) :=
  ⟨_,(fresh slot (trace_iff.mp yes)).1.result,ordered proto d,materialized proto d⟩

theorem absent {o : Object} (hit : h.node i = some o) (miss : o.own k = none) :
    ¬Trace (snapshot i proto k) h j t := by
  intro bad
  have got := snapshot_iff.mp (trace_iff.mp bad)
  rw [missing hit miss] at got
  cases got

end JsProof.Test262.IntrinsicPlans
