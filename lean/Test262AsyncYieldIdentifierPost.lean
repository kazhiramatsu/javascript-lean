import Test262AsyncYieldIdentifierQueue

/-!
A simulation invariant for queued requests. Only starting an actual request consumes a continuation. Promise reactions and even an unsuccessful observer preserve all previous heap changes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldIdentifier
open AsyncEdge (bind_some guard_true)

def Compatible (b : Body) (s : State) : Prop :=
  drive s.here s.emitted s.remaining = some (b.final,b.outputs)

theorem begin_preserves {b : Body} {s t : State} {n : Nat} {ops : Ops}
    (h : beginRequest n s = some (t,ops)) (hs : Compatible b s) :
    Compatible b t ∧ t.path = s.path := by
  obtain ⟨c,rest,rs,ok,done,path⟩ := s
  cases rest with
  | nil => cases h; exact ⟨hs,rfl⟩
  | cons a more =>
    unfold beginRequest at h
    dsimp only at h
    obtain ⟨⟨d,r⟩,step,eq⟩ := bind_some h
    cases eq
    change drive c rs (a :: more) = _ at hs
    rw [drive_cons step] at hs
    exact ⟨hs,rfl⟩

theorem start_preserves {p : Program} {t : State} {ops : Ops}
    (h : launch p = some (t,ops)) :
    Compatible p.body t ∧ t.path = [] := by
  unfold launch at h
  obtain ⟨⟨s,op⟩,step,h⟩ := bind_some h
  obtain ⟨_,_,eq⟩ := bind_some h
  cases eq
  exact begin_preserves step (complete p.body)

theorem dispatch_preserves {s t : State} {ops : Ops} {b : Body} {n : Nat} {job : Job}
    (h : dispatch n s job = some (t,ops)) (hs : Compatible b s) : Compatible b t := by
  obtain ⟨task,outcome⟩ := job
  cases task with
  | resume i =>
    cases outcome with
    | rejected => contradiction
    | fulfilled v =>
      change resume n s i v = _ at h
      unfold resume at h
      obtain ⟨_,_,h⟩ := bind_some h
      obtain ⟨_,_,h⟩ := bind_some h
      obtain ⟨⟨u,more⟩,step,eq⟩ := bind_some h
      cases eq
      exact (begin_preserves step hs).1
  | observe i d q =>
    cases outcome with
    | rejected => contradiction
    | fulfilled v =>
      change observe s i d q v = _ at h
      unfold observe at h
      obtain ⟨_,_,eq⟩ := bind_some h
      split at eq <;> cases eq <;> exact hs
  | report d => cases outcome <;> cases h <;> exact hs

theorem step_preserves {s t : State} {ops : Ops} {b : Body} {n : Nat} {job : Job}
    (h : handle n s job = some (t,ops)) (hs : Compatible b s) :
    Compatible b t ∧ t.path = s.path ++ [mark job] := by
  unfold handle at h
  obtain ⟨⟨u,more⟩,step,eq⟩ := bind_some h
  cases eq
  have ok := dispatch_preserves step hs
  exact ⟨ok,rfl⟩

/-- Even before acceptance, all prefixes agree with the synchronous
machine after accounting for requests that have not yet begun. The
empty tail at acceptance fixes the cursor, heap and complete replies. -/
theorem execution {p s js t} (h : Executed p s js t) :
    t.data.here = p.body.final ∧ t.data.emitted = p.body.outputs ∧
    js.map mark = order p.body ∧ t.data.done = [undef] ∧
    t.data.accepted = clients p.body ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] := by
  obtain ⟨inv,path⟩ := h.post (Compatible p.body) State.path mark
    (fun _ _ h => start_preserves h)
    (fun _ _ _ _ _ h hs => step_preserves h hs)
  have ok : accepted p t.data = true := h.accepted.1
  rw [accepted,Bool.and_eq_true] at ok
  obtain ⟨done,client,ordered⟩ := of_decide_eq_true ok.2
  have empty : t.data.remaining = [] := by
    have e := ok.1
    cases he : t.data.remaining with
    | nil => rfl
    | cons => rw [he] at e; contradiction
  unfold Compatible at inv
  rw [empty,drive] at inv
  obtain ⟨cursor,rs⟩ := Prod.mk.inj (Option.some.inj inv)
  exact ⟨cursor,rs,path.symm.trans ordered,done,client,h.steps.empty,h.accepted.2⟩

theorem job_count {p s js t} (h : Executed p s js t) :
    js.length = budget p := by
  have count := congrArg List.length (execution h).2.2.1
  rw [List.length_map] at count
  exact count

theorem exact_fuel {p s js t} (h : Executed p s js t) (n : Nat) :
    (driver p).run n = some t ↔ budget p ≤ n := by
  rw [h.replay,job_count h]

end JsProof.Test262.AsyncYieldIdentifier
