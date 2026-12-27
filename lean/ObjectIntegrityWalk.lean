import ObjectIntegrityExt

/-! An ordinary SetIntegrityLevel first prevents extensions, takes the
ordered snapshot, then applies the specification's partial descriptors one
key at a time. The bulk operation is justified only after proving that
this complete sequence exists and determines the very same object. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Integrity

open Properties

def close (o : Object) : Object := { o with extensible := false }

inductive Walk (level : Level) : Object → List Key → Object → Prop where
  | done : Walk level o [] o
  | step : o.own k = some d → Applied o k (patch level d) middle →
      Walk level middle ks t → Walk level o (k::ks) t

def Ordinary (level : Level) (o t : Object) : Prop :=
  Walk level (close o) (close o).ownKeys t

variable {level : Level} {o t u : Object} {keys : List Key} {k : Key} {d : Descriptor}

private theorem next_key (hit : o.own k = some d) (step : Applied o k (patch level d) t) :
    t.own k = some (restrict level d) ∧ t.creationOrder = o.creationOrder := by
  have exactStep := step.unique (define_iff.mp (define_key hit level))
  refine ⟨?_,?_⟩
  · rw [exactStep,install_own]
  · rw [step.ordered,hit]; rfl

theorem Walk.available (level : Level) (o : Object) (keys : List Key)
    (present : ∀ k ∈ keys, k ∈ o.creationOrder) : ∃ t, Walk level o keys t := by
  induction keys generalizing o with
  | nil => exact ⟨o,.done⟩
  | cons k ks ih =>
    have existsKey := (o.mem_creationOrder k).mp (present k (.head _))
    cases hit : o.own k with
    | none => rw [hit] at existsKey; cases existsKey
    | some d =>
      have step := define_iff.mp (define_key hit level)
      have order := (next_key hit step).2
      obtain ⟨t,tail⟩ := ih _ (by
        rw [order]
        exact fun j mem => present _ (.tail _ mem))
      exact ⟨t,.step hit step tail⟩

theorem Walk.frame (steps : Walk level o keys t) :
    t.prototype = o.prototype ∧ t.extensible = o.extensible ∧ t.creationOrder = o.creationOrder := by
  induction steps with
  | done => exact ⟨rfl,rfl,rfl⟩
  | step hit change _ ih =>
    exact ⟨ih.1.trans change.frame.1,ih.2.1.trans change.frame.2.1,
      ih.2.2.trans (next_key hit change).2⟩

theorem Walk.skip (steps : Walk level o keys t) (absent : k ∉ keys) : t.own k = o.own k := by
  induction steps with
  | done => rfl
  | step hit change _ ih =>
    exact (ih (fun mem => absent (.tail _ mem))).trans
      (change.frame.2.2 k (fun eq => absent (List.mem_cons.mpr (.inl eq))))

theorem Walk.read (steps : Walk level o keys t) (once : keys.Nodup) (member : k ∈ keys) :
    t.own k = (o.own k).map (restrict level) := by
  induction steps with
  | done => cases member
  | step hit change tail ih =>
    rw [List.nodup_cons] at once
    cases member with
    | head =>
      rw [tail.skip once.1,(next_key hit change).1,hit]
      rfl
    | tail _ rest =>
      rw [ih once.2 rest,change.frame.2.2 k (fun eq => once.1 (eq ▸ rest))]

theorem Ordinary.available (level : Level) (o : Object) : ∃ t, Ordinary level o t := by
  apply Walk.available
  intro k mem
  exact ((close o).mem_creationOrder k).mpr (((close o).mem_ownKeys k).mp mem)

theorem Ordinary.result (steps : Ordinary level o t) (uniq : o.Unique) : t = protect level o := by
  unfold Ordinary at steps
  obtain ⟨proto,ext,order⟩ := steps.frame
  have uniqueAfter : t.Unique := by rw [Object.Unique,order]; exact uniq
  refine equal uniqueAfter proto ext (order.trans (preserves level o).2.2.symm) ?_
  intro q
  rw [own]
  by_cases found : q ∈ (close o).ownKeys
  · exact steps.read (Object.ownKeys_unique uniq) found
  · rw [steps.skip found]
    change o.own q = _
    cases hit : o.own q with
    | none => rfl
    | some d =>
      have existsKey : ((close o).own q).isSome = true := by
        change (o.own q).isSome = true
        rw [hit]; rfl
      exact False.elim (found (((close o).mem_ownKeys q).mpr existsKey))

theorem ordinary_iff (uniq : o.Unique) : Ordinary level o t ↔ t = protect level o := by
  constructor
  · exact fun steps => steps.result uniq
  · intro eq
    obtain ⟨u,steps⟩ := Ordinary.available level o
    rw [eq,← steps.result uniq]
    exact steps

end JsProof.Objects.Integrity
