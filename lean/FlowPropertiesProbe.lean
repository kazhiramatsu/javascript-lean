import FlowPropertiesActions

/-! A trial assignment by the helper uses a sloppy Set even for a
    strict caller. Check its result against the actual readback.
    Only a successful trial triggers a second Set restoring the value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace JsProof.Test262.PropertyComposition
open JsProof.Objects Properties
open Flow.ObjectEffect (lift normal inspect require normal_iff inspect_iff require_iff)
open Flow (Runs)

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {i : ObjectId} {k : Key}
  {old trial : Objects.Value} {w : Bool} {o : Object}

theorem ordinary_read {x : Objects.Value}
    (node : h.node i = some o) (own : o.own k = some (.data old w false true))
    (seen : Get call h i k (.object i) 1 (.normal x,t)) :
    x = old ∧ t = h := by
  have direct : Get call h i k (.object i) 1 (.normal old,h) := ⟨_,.own node own,.data⟩
  cases seen.deterministic direct
  exact ⟨rfl,rfl⟩

theorem trial_entry
    (node : h.node i = some o) (own : o.own k = some (.data old w false true))
    (put : Objects.Set call h i k trial (.object i) 1 (.normal w,t)) :
    ∃ changed, t.node i = some changed ∧
      changed.own k = some (.data (if w then trial else old) w false true) := by
  cases w with
  | false =>
    have unchanged : Objects.Set call h i k trial (.object i) 1 (.normal false,h) :=
      ⟨_,.own node own,.readonly⟩
    cases put.deterministic unchanged
    exact ⟨o,node,own⟩
  | true =>
    let d := Descriptor.data trial true false true
    have edited : Objects.Set call h i k trial (.object i) 1
        (.normal true,h.setNode i (o.put k d)) :=
      ⟨_,.own node own,.data (.replace node own)⟩
    cases put.deterministic edited
    exact ⟨_,Heap.node_setNode node _,o.own_put k d⟩

def restore (call : Calls S) (i : ObjectId) (k : Key) (old : Objects.Value)
    (changed : Bool) : Code S :=
  if changed then assign call i k old true else .done ()

theorem restore_iff :
    Runs sys (restore call i k old w) h () t ↔
      (w = true ∧ Objects.Set call h i k old (.object i) 1 (.normal true,t)) ∨
      (w = false ∧ t = h) := by
  cases w with
  | true =>
    refine ⟨fun run => .inl ⟨rfl,assign_iff.mp run⟩,?_⟩
    rintro (⟨_,run⟩ | ⟨bad,_⟩)
    · exact assign_iff.mpr run
    · cases bad
  | false =>
    constructor
    · intro run
      exact .inr ⟨rfl,(Runs.done_iff.mp run).2.symm⟩
    · rintro (⟨bad,_⟩ | ⟨_,rfl⟩)
      · cases bad
      · exact .done

def writeProbe (call : Calls S) (i : ObjectId) (k : Key) (old trial : Objects.Value)
    (w : Bool) : Code S :=
  seq (assign call i k trial w)
    (seq (observe call i k trial w) (restore call i k old w))

theorem write_iff (node : h.node i = some o)
    (own : o.own k = some (.data old w false true)) :
    Runs sys (writeProbe call i k old trial w) h () t ↔ WriteProbe call h i k old trial w t := by
  rw [writeProbe,seq_iff]
  constructor
  · rintro ⟨mid,assigned,tail⟩
    have put := assign_iff.mp assigned
    obtain ⟨_,here,entry⟩ := trial_entry node own put
    obtain ⟨after,checked,last⟩ := seq_iff.mp tail
    obtain ⟨v,read,sameValue⟩ := observe_iff.mp checked
    cases (ordinary_read here entry read).2
    exact ⟨_,v,put,read,sameValue,restore_iff.mp last⟩
  · rintro ⟨mid,v,put,read,sameValue,last⟩
    exact ⟨mid,assign_iff.mpr put,seq_iff.mpr
      ⟨mid,observe_iff.mpr ⟨v,read,sameValue⟩,restore_iff.mpr last⟩⟩

theorem collision (node : h.node i = some o)
    (own : o.own k = some (.data old false false true)) :
    ¬ Runs sys (writeProbe call i k old old false) h () t := by
  intro run
  obtain ⟨mid,v,put,read,bad,_⟩ := (write_iff node own).mp run
  obtain ⟨_,here,entry⟩ := trial_entry node own put
  have eq : v = old := (ordinary_read here entry read).1
  cases ((same_iff _ _).mpr eq).symm.trans bad

end JsProof.Test262.PropertyComposition

#print axioms JsProof.Test262.PropertyComposition.ordinary_read
#print axioms JsProof.Test262.PropertyComposition.trial_entry
#print axioms JsProof.Test262.PropertyComposition.restore_iff
#print axioms JsProof.Test262.PropertyComposition.write_iff
#print axioms JsProof.Test262.PropertyComposition.collision
