import ObjectIntegrityOrdinary

/-! What an integrity check can learn from a partial own-property table.
A positive result needs a complete table or a guarantee that survives
subsequent successful descriptor updates. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Integrity

open Properties

variable {level : Level} {o t u : Object} {k : Key} {d : Descriptor} {fields : Fields}

theorem Holds.existing (closed : Holds level o) (step : Applied o k fields t) :
    ∃ d, o.own k = some d ∧ Satisfies level d := by
  cases hit : o.own k with
  | none =>
    obtain ⟨_,⟨_,ok⟩,_⟩ := step
    rw [hit] at ok
    have bad := ok.1
    rw [closed.1] at bad
    cases bad
  | some d => exact ⟨d,rfl,closed.2 k d hit⟩

/-- A successful redefinition on a frozen object leaves that object
identical. This does not exclude setter effects elsewhere in the heap. -/
theorem frozen_unchanged (frozen : Holds .frozen o) (step : Applied o k fields t) : t = o := by
  obtain ⟨d,hit,fixed,locked⟩ := frozen.existing step
  cases d with
  | data v w e c =>
    change c = false at fixed
    change w = false at locked
    cases fixed
    cases locked
    exact preserves_frozen hit step
  | accessor g s e c =>
    change c = false at fixed
    cases fixed
    exact preserves_accessor hit step

theorem sealed_preserved (sealed : Holds .sealed o) (step : Applied o k fields t) : Holds .sealed t := by
  obtain ⟨d,hit,fixed,_⟩ := sealed.existing step
  refine ⟨step.frame.2.1.trans sealed.1,?_⟩
  intro j next found
  by_cases same : j = k
  · cases same
    obtain ⟨value,⟨_,permit⟩,actual⟩ := step.result
    rw [found] at actual
    cases actual
    rw [hit] at permit
    have compatible : Permitted d (fields.merge d) := permit.1
    rcases compatible with can | rule
    · rw [fixed] at can
      cases can
    · have eq : fields.merge d = next := permit.2
      exact ⟨eq ▸ rule.1.1,by cases next <;> trivial⟩
  · rw [step.frame.2.2 _ same] at found
    exact sealed.2 j next found

theorem Holds.redefine (old : Holds level o) (step : Applied o k fields t) : Holds level t := by
  cases level with
  | sealed => exact sealed_preserved old step
  | frozen => rw [frozen_unchanged old step]; exact old

inductive Updates : Object → Object → Prop where
  | unchanged : Updates a a
  | next : Applied a key desc b → Updates b c → Updates a c

theorem Holds.updates (old : Holds level o) (steps : Updates o t) : Holds level t := by
  induction steps with
  | unchanged => exact old
  | next step _ rest => exact rest (old.redefine step)

theorem frozen_stable (old : Holds .frozen o) (steps : Updates o t) : t = o := by
  induction steps with
  | unchanged => rfl
  | next step _ rest => exact (rest (old.redefine step)).trans (frozen_unchanged old step)

/-- A Script projection may omit unobservable own properties. It must
agree on extensibility and every represented descriptor. -/
def View (visible full : Object) : Prop :=
  visible.extensible = full.extensible ∧
    ∀ k d, visible.own k = some d → full.own k = some d

theorem View.preserved (smaller : View o t) (level : Level) :
    View (protect level o) (protect level t) := by
  refine ⟨rfl,?_⟩
  intro k d found
  rw [own] at found ⊢
  cases hit : o.own k with
  | none => rw [hit] at found; cases found
  | some x =>
    rw [smaller.2 k x hit]
    rw [hit] at found
    exact found

theorem View.reflects (smaller : View o t) (held : Holds level t) : Holds level o :=
  ⟨smaller.1.trans held.1,fun k d hit => held.2 k d (smaller.2 k d hit)⟩

theorem View.failure (smaller : View o t) (bad : test level o = false) : test level t = false := by
  cases actual : test level t with
  | false => rfl
  | true =>
    have yes := test_iff.mpr (smaller.reflects (test_iff.mp actual))
    rw [bad] at yes
    cases yes

theorem protected_view (smaller : View o t) (level : Level) :
    test level (protect level o) = true ∧ test level (protect level t) = true ∧
    View (protect level o) (protect level t) :=
  ⟨test_after _ _,test_after _ _,smaller.preserved level⟩

end JsProof.Objects.Integrity
