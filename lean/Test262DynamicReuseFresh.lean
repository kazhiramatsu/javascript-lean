import Test262DynamicReuseCapabilities

/-!
The two promise identities inhabit distinct nodes in the same realm. Both have the same internal prototype. Their inherited constructor is the intrinsic promise constructor. There are no reactions on these promises and publication order is unrestricted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicReuse
open DynamicActive (Tasks deliver)
open DynamicActive.Intrinsic (realm key noGetter)
open DynamicInvoke (Covers Settled answer reply Quiet)
open Objects (Heap)

def objectId (i : Nat) := 9+i

def heap : Heap Unit :=
  ⟨realm.nodes ++ [{prototype := some 1},{prototype := some 1}],()⟩

structure PromiseView (i : Nat) : Prop where
  ctor : Objects.Get noGetter heap (objectId i) (key "constructor") (.object (objectId i)) 4
    (.normal (.object 4),heap)
  prototype : (heap.node (objectId i)).bind Objects.Object.prototype = some 1
  expected : Objects.Get noGetter heap 4 (key "prototype") (.object 4) 4
    (.normal (.object 1),heap)

theorem properties :
    PromiseView 0 ∧ PromiseView 1 ∧ objectId 0 ≠ objectId 1 :=
  ⟨⟨Objects.get_iff.mpr rfl,rfl,Objects.get_iff.mpr rfl⟩,
    ⟨Objects.get_iff.mpr rfl,rfl,Objects.get_iff.mpr rfl⟩,by decide⟩

def NoHandlers (s : Tasks) : Prop := ∀ ids, Covers s ids →
    ∃ t, deliver s (ids.map reply) = some t ∧ t.queue = [] ∧ t.unhandled = [] ∧
      t.lookup 0 = some (.settled answer) ∧ t.lookup 1 = some (.settled answer)

theorem Issued.delivered {path p} (ok : Issued path p) : NoHandlers (last p {}).tasks := by
  rw [ok.pending]
  intro ids all
  have quiet : Quiet (blank Unit) := DynamicInvoke.start.allocate.allocate
  obtain ⟨t,steps,count,queue,unhandled,settled⟩ := quiet.complete ids all
  exact ⟨t,steps,queue,unhandled,settled 0 (by rw [count]; exact Nat.zero_lt_succ _),
    settled 1 (by rw [count]; exact Nat.lt_succ_self _)⟩

structure Distinguished (path : String) (p : Paths) : Prop where
  imports : Issued path p
  distinct : Async.Value.same (.promise 0) (.promise 1) = false
  differentObjects : objectId 0 ≠ objectId 1
  first : PromiseView 0
  second : PromiseView 1
  quiet : NoHandlers (last p {}).tasks

theorem Issued.distinguished {path p} (h : Issued path p) : Distinguished path p :=
  ⟨h,h.distinct,properties.2.2,properties.1,properties.2.1,h.delivered⟩

end JsProof.Test262.DynamicReuse
