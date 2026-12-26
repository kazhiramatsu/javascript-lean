import Test262ClassProperties
import Test262ClassBudget
import Test262PropertyResults

/- Public deletion may expose an inherited descriptor. This proof
   tracks the helper's actual write, restoration and deletion, even
   when the caller runs further statements in the mutated heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithProperties
open Values Objects

theorem Probe.deterministic {call : Calls Memory} {h a b : Store} {i : ObjectId} {k : Key}
    {old test : Objects.Value} {e : Bool}
    (left : Probe call h i k old test e a) (right : Probe call h i k old test e b) :
    a = b := by
  obtain ⟨_,x,_,_,_,_,_,_,writeX,_,_,deleteX,_⟩ := left
  obtain ⟨_,y,_,_,_,_,_,_,writeY,_,_,deleteY,_⟩ := right
  have ready := writeX.deterministic writeY
  subst y
  exact (Prod.mk.inj (Option.some.inj (deleteX.symm.trans deleteY))).2

theorem Probe.state {call : Calls Memory} {h after : Store} {i : ObjectId} {key : Text}
    {old test : Objects.Value} {e : Bool}
    (run : Probe call h i (.string key) old test e after) :
    ∃ original, h.node i = some original ∧
      after = trip h i original (.string key) old test e := by
  have copy := run
  obtain ⟨o,_,_,_,node,own,_⟩ := copy
  exact ⟨o,node,run.deterministic (trip_probe call node own test)⟩

theorem trip_preserves_other (h : Store) {i j : ObjectId} (o : Object) (k : Key)
    (old test : Objects.Value) (e : Bool) (different : j ≠ i) :
    (trip h i o k old test e).node j = h.node j := by
  simp only [trip, Heap.node_setNode_other _ different]

theorem trip_preserves_target {h : Store} {i : ObjectId} {o : Object}
    (k : Key) (old test : Objects.Value) (e : Bool) (node : h.node i = some o) :
    ∃ last, (trip h i o k old test e).node i = some last ∧
      last.prototype = o.prototype ∧ last.own k = none ∧
      ∀ key, key ≠ k → last.own key = o.own key := by
  let changed := o.put k (.data test true e true)
  let restored := changed.put k (.data old true e true)
  have afterWrite := Heap.node_setNode node changed
  have afterRestore := Heap.node_setNode afterWrite restored
  have afterDelete := Heap.node_setNode afterRestore (restored.erase k)
  refine ⟨_,afterDelete,rfl,restored.own_erase k,?_⟩
  intro key other
  exact (restored.own_erase_other other).trans
    ((changed.own_put_other other _).trans (o.own_put_other other _))

theorem Verified.reveals {r : Request} {h after : Store} {i p : ObjectId}
    {o ancestor : Object} {entry : Descriptor}
    (run : Verified r h after) (target : r.target.id h = some i)
    (node : h.node i = some o) (link : o.prototype = some p) (distinct : p ≠ i)
    (above : h.node p = some ancestor) (owns : ancestor.own (.string r.key) = some entry)
    (n : Nat) :
    search after i (.string r.key) (n+2) = some (some ⟨p,entry⟩) := by
  obtain ⟨j,old,test,found,_,_,_,_,probe⟩ := run
  have same := Option.some.inj (found.symm.trans target)
  subst j
  obtain ⟨original,present,updated⟩ := (probe (fun _ _ _ state => (.typeError,state))).state
  cases Option.some.inj (node.symm.trans present)
  subst after
  obtain ⟨last,hit,proto,absent,_⟩ := trip_preserves_target (.string r.key) old test r.enumerable node
  exact Search.run (.parent hit absent (proto.trans link)
    (.own ((trip_preserves_other _ _ _ _ _ _ distinct).trans above) owns))

theorem Completes.after_probe {r : Request} {f : Apply} {h final : Store} {rest : List Step}
    (done : Completes f h (.probe r::rest) final) :
    ∃ next i last, r.target.id h = some i ∧ next.node i = some last ∧
      last.own (.string r.key) = none ∧ (∀ a, findSlot next a = findSlot h a) ∧
      Completes f next rest final := by
  cases done with
  | step first tail =>
    cases first with
    | probe run =>
      obtain ⟨i,last,target,node,missing,frame⟩ := run.deleted
      exact ⟨_,i,last,target,node,missing,fun a => by rw [findSlot,frame]; rfl,tail⟩

theorem Completes.more {f g : Apply} (more : Preserves f g)
    {h final : Store} {ss : List Step} (done : Completes f h ss final) :
    Completes g h ss final := by
  induction done with
  | done => exact .done
  | step first _ ih =>
    cases first with
    | standard observed passed => exact .step (.standard (more.observation _ _ _ observed) passed) ih
    | same read yields => exact .step (.same read yields) ih
    | write writes => exact .step (.write writes) ih
    | probe verified => exact .step (.probe verified) ih

theorem Script.more {p : Script} {fuel : Nat} (extra : Nat) (ok : p.success fuel) :
    p.success (fuel + extra) := by
  obtain ⟨h,final,init,done⟩ := ok
  have more := depth_add fuel extra
  exact ⟨h,final,more.declarations _ _ _ init,done.more more⟩

end JsProof.Test262.Classes.WithProperties
