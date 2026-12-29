import ObjectIteratorProposalGroup

/-! The executable grouping helper and its fuel-independent relation
agree. The relation retains the command boundary at a last partial
yield so that neither a later next nor return reopens the source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Objects.Iteration.Proposal.Group
open Helper (Memory phase completed)
variable {S : Type} {m : Machine S} {h : Memory S} {saved : Option Cursor}
    {op : Helper.Request} {out other : Output S}

theorem enough_demand (run : Demanded m h saved out) :
    ∃ lower, ∀ fuel ≥ lower, demand m fuel h saved = some out := by
  cases run with
  | exhausted => exact ⟨0,fun _ _ => rfl⟩
  | observed visited produced =>
    obtain ⟨bound,exec⟩ := enough visited
    refine ⟨bound,fun k ge => ?_⟩
    rw [demand,exec k ge]
    exact produced

theorem enough_resume (run : Resumed m h saved op out) :
    ∃ lower, ∀ fuel ≥ lower, resume m fuel h saved op = some out := by
  cases run with
  | busy running =>
    refine ⟨0,fun _ _ => ?_⟩
    unfold resume
    rw [running]
  | stopped ended =>
    refine ⟨0,fun _ _ => ?_⟩
    unfold resume
    rw [ended]
  | before initial closed =>
    refine ⟨0,fun _ _ => ?_⟩
    unfold resume
    rw [initial]
    exact cancel_iff.mpr closed
  | after paused live closed =>
    refine ⟨0,fun _ _ => ?_⟩
    unfold resume
    rw [paused]
    dsimp only
    rw [ite_eq_left live]
    exact cancel_iff.mpr closed
  | final paused empty =>
    refine ⟨0,fun _ _ => ?_⟩
    unfold resume
    rw [paused]
    dsimp only
    rw [empty]
    rfl
  | first initial ran =>
    obtain ⟨bound,exec⟩ := enough_demand ran
    refine ⟨bound,fun k ge => ?_⟩
    unfold resume
    rw [initial]
    exact exec k ge
  | next paused ran =>
    obtain ⟨bound,exec⟩ := enough_demand ran
    refine ⟨bound,fun k ge => ?_⟩
    unfold resume
    rw [paused]
    exact exec k ge

theorem resume_iff : (∃ fuel, resume m fuel h saved op = some out) ↔ Resumed m h saved op out := by
  constructor
  · rintro ⟨_,run⟩; exact resumed run
  · intro run
    obtain ⟨n,exec⟩ := enough_resume run
    exact ⟨_,exec n (Nat.le_refl _)⟩

theorem deterministic (one : Resumed m h saved op out) (two : Resumed m h saved op other) :
    out = other := by
  obtain ⟨i,a⟩ := enough_resume one
  obtain ⟨j,b⟩ := enough_resume two
  exact Option.some.inj ((a (max i j) (Nat.le_max_left _ _)).symm.trans
    (b (max i j) (Nat.le_max_right _ _)))

theorem reentry (m : Machine S) (h : Memory S) (saved : Option Cursor) (op : Helper.Request) :
    Resumed m (phase h .executing) saved op (saved,.typeError,phase h .executing) :=
  .busy rfl

theorem after_partial (finished : h.extra.phase = .suspendedYield none) (op : Helper.Request) :
    Resumed m h none op (complete m h) := by
  cases op with
  | leave => exact .final finished rfl
  | next => exact .next finished .exhausted

theorem after_completion (ended : h.extra.phase = .completed) (op : Helper.Request) :
    Resumed m h saved op (none,completed m.resultProto h) := .stopped ended

theorem fresh_output {items : List Value}
    (made : emit m (.normal (.yieldArray items saved),h) = some out) :
    ∃ arr i t j u, Arrays.literal (some m.arrayProto) (items.map some) = some arr ∧
      h.allocate arr = (i,t) ∧ h.node i = none ∧ t.node i = some arr ∧
      IteratorResult.Created (phase t (.suspendedYield none)) m.resultProto (.object i) false j u ∧
      i ≠ j ∧ out = (saved,.normal (.object j),u) := by
  rw [emit] at made
  obtain ⟨arr,lit,eq⟩ := Assign.bind_some_iff.mp made
  cases eq
  let i := (h.allocate arr).1
  let t := (h.allocate arr).2
  have fresh := IteratorResult.created (phase t (.suspendedYield none)) m.resultProto (.object i) false
  refine ⟨arr,i,t,_,_,lit,rfl,h.allocate_fresh _,h.node_allocate _,fresh,?_,rfl⟩
  intro eq
  have present : (phase t (.suspendedYield none)).node i = some arr := h.node_allocate arr
  rw [eq,fresh.1] at present
  cases present

end JsProof.Objects.Iteration.Proposal.Group
