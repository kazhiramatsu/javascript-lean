import ObjectToPrimitive

/-! The selected candidate can never be an object. A successful result
comes from a call with the original object as receiver and no arguments.
The fallback is justified by either a non-callable or an object result. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Conversion

def IsPrimitive : Value → Prop
  | .object _ => False
  | _ => True

variable {S : Type} {ops : Operations S} {h t u : Heap S} {i j : ObjectId} {k : Key}
  {hint : Hint} {v e method : Value}

theorem candidate_iff {x : Value} : candidate x = some v ↔ x = v ∧ IsPrimitive v := by
  constructor
  · intro ok
    cases x with
    | object => cases ok
    | _ => cases ok; exact ⟨rfl,True.intro⟩
  · rintro ⟨rfl,primitive⟩
    cases x with
    | object => cases primitive
    | _ => rfl

theorem object_iff : candidate v = none ↔ ∃ i, v = .object i := by
  constructor
  · intro eq
    cases v with
    | object => exact ⟨_,rfl⟩
    | _ => cases eq
  · rintro ⟨_,rfl⟩; rfl

theorem Attempts.accepted (step : Attempts ops h i k (.normal (some v),t)) :
    IsPrimitive v ∧ ∃ method start, ops.get h i k = some (.normal method,start) ∧
      ops.callable start method = true ∧ ops.call start method (.object i) [] = some (.normal v,t) := by
  have ok := step.run
  obtain ⟨⟨c,start⟩,get,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal m =>
    dsimp only [Outcome.bind] at rest
    split at rest
    · next callable =>
      obtain ⟨⟨result,after⟩,called,mapped⟩ := Assign.map_some rest
      cases result with
      | normal value =>
        have found : candidate value = some v := Completion.normal.inj (congrArg Prod.fst mapped)
        have same : after = t := congrArg Prod.snd mapped
        obtain ⟨rfl,primitive⟩ := candidate_iff.mp found
        subst after
        exact ⟨primitive,m,start,get,callable,called⟩
      | _ => cases mapped
    · cases rest
  | _ => cases rest

theorem Attempts.fallback (step : Attempts ops h i k (.normal none,t)) :
    ∃ method start, ops.get h i k = some (.normal method,start) ∧
      ((ops.callable start method = false ∧ start = t) ∨
      ops.callable start method = true ∧ ∃ j,
        ops.call start method (.object i) [] = some (.normal (.object j),t)) := by
  obtain ⟨⟨c,start⟩,get,rest⟩ := Assign.bind_some_iff.mp step.run
  cases c with
  | normal m =>
    dsimp only [Outcome.bind] at rest
    split at rest
    · next callable =>
      obtain ⟨⟨result,after⟩,called,mapped⟩ := Assign.map_some rest
      cases result with
      | normal value =>
        have missed : candidate value = none := Completion.normal.inj (congrArg Prod.fst mapped)
        have same : after = t := congrArg Prod.snd mapped
        obtain ⟨j,rfl⟩ := object_iff.mp missed
        subst after
        exact ⟨m,start,get,.inr ⟨callable,j,called⟩⟩
      | _ => cases mapped
    · next skipped =>
      cases rest
      exact ⟨m,_,get,.inl ⟨Bool.eq_false_iff.mpr skipped,rfl⟩⟩
  | _ => cases rest

theorem Ordinary.accepted (steps : Ordinary ops h i hint (.normal v,t)) :
    Attempts ops h i hint.first (.normal (some v),t) ∨
    ∃ next, Attempts ops h i hint.first (.normal none,next) ∧
      Attempts ops next i hint.second (.normal (some v),t) := by
  obtain ⟨⟨first,next⟩,ran,rest⟩ := Assign.bind_some_iff.mp steps.run
  cases first with
  | normal x =>
    cases x with
    | none =>
      obtain ⟨⟨second,final⟩,ok,eq⟩ := Assign.map_some rest
      cases second with
      | normal candidate =>
        cases candidate with
        | none => cases eq
        | some => cases eq; exact .inr ⟨next,attempt_iff.mp ran,attempt_iff.mp ok⟩
      | _ => cases eq
    | some => cases rest; exact .inl (attempt_iff.mp ran)
  | _ => cases rest

theorem Ordinary.primitive (steps : Ordinary ops h i hint (.normal v,t)) : IsPrimitive v := by
  rcases steps.accepted with first|⟨_,_,second⟩
  · exact first.accepted.1
  · exact second.accepted.1

theorem first_primitive (get : ops.get h i hint.first = some (.normal method,u))
    (callable : ops.callable u method = true)
    (called : ops.call u method (.object i) [] = some (.normal v,t))
    (primitive : IsPrimitive v) : ordinary ops h i hint = some (.normal v,t) := by
  have tried := Attempts.called get callable called
  change Attempts _ _ _ _ (.normal (candidate v),t) at tried
  rw [candidate_iff.mpr ⟨rfl,primitive⟩] at tried
  exact (Ordinary.immediate tried).run

theorem object_fallback (get : ops.get h i hint.first = some (.normal method,u))
    (callable : ops.callable u method = true)
    (called : ops.call u method (.object i) [] = some (.normal (.object j),t)) :
    ordinary ops h i hint = (attempt ops t i hint.second).map finish := by
  rw [ordinary,(Attempts.called get callable called).run]
  rfl

theorem first_get_throws (get : ops.get h i hint.first = some (.throwValue e,t)) :
    ordinary ops h i hint = some (.throwValue e,t) :=
  (Ordinary.thrown (.thrown get)).run

theorem first_call_throws (get : ops.get h i hint.first = some (.normal method,u))
    (callable : ops.callable u method = true)
    (called : ops.call u method (.object i) [] = some (.throwValue e,t)) :
    ordinary ops h i hint = some (.throwValue e,t) :=
  (Ordinary.thrown (.called get callable called)).run

theorem exhausted (first : Attempts ops h i hint.first (.normal none,t))
    (second : Attempts ops t i hint.second (.normal none,u)) :
    ordinary ops h i hint = some (.typeError,u) :=
  (Ordinary.fallback first second).run

end JsProof.Objects.Conversion
