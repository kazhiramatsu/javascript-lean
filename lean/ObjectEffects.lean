import ObjectRules

/- Ordinary descriptor effects. False is a refusal with the original heap.
   Accessor calls can have arbitrary post-states, even on abrupt completion. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects

variable {S : Type} {h after : Heap S} {call : Calls S} {base : ObjectId}
  {key : Key} {value receiver : Value} {fuel : Nat} {d : Option Descriptor}
  {r : Outcome S Value} {w : Outcome S Bool}

-- An ordinary data write can replace only a writable own property or
-- introduce an own property on an extensible receiver.
def Commit (h : Heap S) (key : Key) (value receiver : Value) (after : Heap S) : Prop :=
  ∃ i o entry, receiver = .object i ∧ h.node i = some o ∧
    o.replacement key value = some entry ∧ after = h.setNode i (o.put key entry)

theorem WriteData.effects (step : WriteData h key value receiver w) :
    w = (.normal false,h) ∨ (∃ out, Commit h key value receiver out ∧ w = (.normal true,out)) := by
  cases step with
  | replace hit own =>
    exact .inr ⟨_,⟨_,_,_,rfl,hit,by rw [Object.replacement,own],rfl⟩,rfl⟩
  | create hit own ext =>
    exact .inr ⟨_,⟨_,_,_,rfl,hit,by simp only [Object.replacement,own,ext,ite_true],rfl⟩,rfl⟩
  | _ => exact .inl rfl

theorem Object.replacement_spec {o : Object} {entry : Descriptor}
    (replaced : o.replacement key value = some entry) :
    ∃ e c, entry = .data value true e c ∧
      ((o.own key = none ∧ o.extensible = true ∧ e = true ∧ c = true) ∨
        ∃ old, o.own key = some (.data old true e c)) := by
  unfold Object.replacement at replaced
  cases old : o.own key with
  | none =>
    rw [old] at replaced
    cases ext : o.extensible <;> rw [ext] at replaced
    · cases replaced
    · cases replaced; exact ⟨_,_,rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  | some desc =>
    rw [old] at replaced
    cases desc with
    | accessor => cases replaced
    | data prior writable =>
      cases writable <;> cases replaced
      exact ⟨_,_,rfl,.inr ⟨prior,rfl⟩⟩

-- Other identities, other keys, prototype, extensibility, property order
-- for existing keys, uniqueness and client state all survive a data write.
theorem Commit.frame (step : Commit h key value receiver after) :
    after.extra = h.extra ∧
    ∃ i o changed e c, receiver = .object i ∧ h.node i = some o ∧
      after.node i = some changed ∧ changed.own key = some (.data value true e c) ∧
      ((o.own key = none ∧ o.extensible = true ∧ e = true ∧ c = true) ∨
        ∃ old, o.own key = some (.data old true e c)) ∧
      changed.prototype = o.prototype ∧ changed.extensible = o.extensible ∧
      (∀ j, j ≠ i → after.node j = h.node j) ∧
      (∀ q, q ≠ key → changed.own q = o.own q) ∧
      (changed.creationOrder =
        if (o.own key).isSome then o.creationOrder else o.creationOrder ++ [key]) ∧
      (o.Unique → changed.Unique) := by
  obtain ⟨i,o,entry,rfl,hit,replaced,rfl⟩ := step
  obtain ⟨e,c,rfl,prior⟩ := Object.replacement_spec replaced
  exact ⟨rfl,i,o,_,e,c,rfl,hit,Heap.node_setNode hit _,o.own_put _ _,prior,rfl,rfl,
    fun _ ne => h.node_setNode_other ne _,fun _ ne => o.own_put_other ne _,
    o.creationOrder_put _ _,fun unique => unique.put _ _⟩

theorem Read.effects (step : Read call h receiver d r) :
    (∃ v, r = (.normal v,h)) ∨
    ∃ g s e c, d = some (.accessor (some g) s e c) ∧ r = call g receiver [] h := by
  cases step with
  | getter => exact .inr ⟨_,_,_,_,rfl,rfl⟩
  | _ => exact .inl ⟨_,rfl⟩

theorem Write.effects (step : Write call h key value receiver d w) :
    w = (.normal false,h) ∨ (∃ out, Commit h key value receiver out ∧ w = (.normal true,out)) ∨
    ∃ g s e c, d = some (.accessor g (some s) e c) ∧
      w = Outcome.map (fun _ => true) (call s receiver [value] h) := by
  cases step with
  | absent data | data data => exact data.effects.elim Or.inl (fun m => .inr (.inl m))
  | setter => exact .inr (.inr ⟨_,_,_,_,rfl,rfl⟩)
  | _ => exact .inl rfl

theorem Get.effects (step : Get call h base key receiver fuel r) :
    (∃ v, r = (.normal v,h)) ∨
    ∃ owner g s e c, Search h base key fuel (some ⟨owner,.accessor (some g) s e c⟩) ∧
      r = call g receiver [] h := by
  obtain ⟨hit,found,read⟩ := step
  rcases read.effects with pure | ⟨g,s,e,c,entry,eq⟩
  · exact .inl pure
  cases hit with
  | none => cases entry
  | some hit =>
    cases hit
    cases entry
    exact .inr ⟨_,_,_,_,_,found,eq⟩

theorem Set.effects (step : Set call h base key value receiver fuel w) :
    w = (.normal false,h) ∨ (∃ out, Commit h key value receiver out ∧ w = (.normal true,out)) ∨
    ∃ owner g s e c, Search h base key fuel (some ⟨owner,.accessor g (some s) e c⟩) ∧
      w = Outcome.map (fun _ => true) (call s receiver [value] h) := by
  obtain ⟨hit,found,write⟩ := step
  rcases write.effects with refused | stored | ⟨g,s,e,c,entry,eq⟩
  · exact .inl refused
  · exact .inr (.inl stored)
  cases hit with
  | none => cases entry
  | some hit =>
    cases hit
    cases entry
    exact .inr (.inr ⟨_,_,_,_,_,found,eq⟩)

theorem Set.reject_preserves (step : Set call h base key value receiver fuel (.normal false,after)) :
    after = h := by
  rcases step.effects with refused | ⟨_,_,stored⟩ | ⟨_,_,s,_,_,_,eq⟩
  · cases refused; rfl
  · cases stored
  · cases invoked : call s receiver [value] h with
    | mk completion state =>
      rw [invoked] at eq
      cases completion <;> cases eq

theorem Get.throw_origin {err : Value}
    (step : Get call h base key receiver fuel (.throwValue err,after)) :
    ∃ g, call g receiver [] h = (.throwValue err,after) := by
  rcases step.effects with ⟨_,pure⟩ | ⟨_,g,_,_,_,_,eq⟩
  · cases pure
  · exact ⟨g,eq.symm⟩

theorem Set.throw_origin {err : Value}
    (step : Set call h base key value receiver fuel (.throwValue err,after)) :
    ∃ s, call s receiver [value] h = (.throwValue err,after) := by
  rcases step.effects with refused | ⟨_,_,stored⟩ | ⟨_,_,s,_,_,_,eq⟩
  · cases refused
  · cases stored
  · refine ⟨s,?_⟩
    cases invoked : call s receiver [value] h with
    | mk completion state =>
      rw [invoked] at eq
      cases completion <;> cases eq
      rfl

theorem Set.strict (step : Set call h base key value receiver fuel w) :
    strictSet call h base key value receiver fuel = some (strictResult value w) := by
  rw [strictSet,set_iff.mp step]; rfl

theorem Set.strict_refused (step : Set call h base key value receiver fuel (.normal false,after)) :
    strictSet call h base key value receiver fuel = some (.typeError,h) := by
  rw [step.strict,step.reject_preserves]; rfl

theorem Set.strict_success (step : Set call h base key value receiver fuel (.normal true,after)) :
    strictSet call h base key value receiver fuel = some (.normal value,after) :=
  step.strict

end JsProof.Objects
