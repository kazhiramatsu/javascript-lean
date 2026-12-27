import Test262DataViewByteBounds

/-! A successful run evaluates all statements in order. All tests
must execute, including those after an expected exception. A consumer
cannot observe the discarded result of an unchecked abrupt call. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewBytes
open Objects DataViews

inductive Step (h : World) : Action → Option Event → World → Prop where
  | bind : h.scope.bind nm init fresh = some s →
      Step h (.bind nm init fresh) none {h with scope := s}
  | factory : DataViewBytes.factory h.scope nm key ret = some (m,s) →
      Step h (.factory nm key ret) none {h with scope := s,methods := m::h.methods}
  | invoke : Observed h (.apply c) e t → capture t.scope sink e = some s →
      Step h (.invoke c sink) (some e) {t with scope := s}
  | test : Observed h src e t → e.accepts t.scope expected = true →
      Step h (.test src expected) (some e) t

inductive Runs : World → Program → List Event → World → Prop where
  | nil : Runs h [] [] h
  | cons : Step h s event t → Runs t rest events u →
      Runs h (s :: rest) (record event events) u

variable {h t u : World} {s : Action} {out : Option Event} {ss : Program}
    {trace : List Event}

theorem step_iff : step h s = some (out,t) ↔ Step h s out t := by
  constructor
  · intro ok
    cases s with
    | bind nm init fresh =>
      rw [step] at ok
      obtain ⟨_,found,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact .bind found
    | factory nm key ret =>
      rw [step] at ok
      obtain ⟨⟨_,_⟩,found,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact .factory found
    | invoke c sink =>
      rw [step] at ok
      obtain ⟨⟨_,_⟩,eval,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,bound,done⟩ := Assign.bind_some_iff.mp rest
      cases done;exact .invoke (observed_iff.mp eval) bound
    | test src expected =>
      rw [step] at ok
      obtain ⟨⟨event,current⟩,eval,rest⟩ := Assign.bind_some_iff.mp ok
      dsimp only [guard] at rest
      cases valid : event.accepts current.scope expected with
      | true =>
        rw [valid] at rest
        cases rest;exact .test (observed_iff.mp eval) valid
      | false => rw [valid] at rest;cases rest
  · intro done
    cases done with
    | bind found | factory found => rw [step,found];rfl
    | invoke eval bound =>
      rw [step,observed_iff.mpr eval]
      dsimp only [Bind.bind,Option.bind]
      rw [bound];rfl
    | test eval accepted =>
      rw [step,observed_iff.mpr eval]
      dsimp only [Bind.bind,Option.bind]
      rw [accepted];rfl

theorem run_iff : run h ss = some (trace,t) ↔ Runs h ss trace t := by
  constructor
  · induction ss generalizing h trace with
    | nil => intro eq;cases eq;exact .nil
    | cons s ss ih =>
      intro eq
      rw [run] at eq
      obtain ⟨⟨observed,r⟩,first,rest⟩ := Assign.bind_some_iff.mp eq
      obtain ⟨⟨events,last⟩,suffix,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .cons (step_iff.mp first) (ih suffix)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih =>
      rw [run,step_iff.mpr first]
      dsimp only [Bind.bind,Option.bind]
      rw [ih];rfl

theorem Runs.unique {other : List Event} (one : Runs h ss trace t)
    (two : Runs h ss other u) : trace = other ∧ t = u := by
  cases Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))
  exact ⟨rfl,rfl⟩

theorem Runs.asserted {src : Source} {expected : DataViewRange.Expect}
    (done : Runs h ss trace t) (member : Action.test src expected ∈ ss) :
    ∃ before e after, Observed before src e after ∧ e.accepts after.scope expected = true := by
  induction done with
  | nil => cases member
  | cons step _ ih =>
    cases member with
    | head => cases step with | test seen matched => exact ⟨_,_,_,seen,matched⟩
    | tail _ later => exact ih later

end JsProof.Test262.DataViewBytes
