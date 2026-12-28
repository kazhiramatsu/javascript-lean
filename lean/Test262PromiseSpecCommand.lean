import Test262PromiseRepresentation

/-!
The executable command interpreter and relational semantics simulate one
another for every client command list from every represented store.
-/

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSpec
open Async (Outcome Job Promise State)
open AsyncEdge (Driver World)
variable {K D : Type}

variable {s t : Async.State K} {m n : Machine K} {op : Command K} {ops : List (Command K)}

/-- Completeness for a single synchronous command. -/
theorem Action.execute (a : Action m op n) (rep : Represents s m) :
    ∃ t, op.apply s = some t ∧ Represents t n := by
  cases a with
  | create => exact ⟨_,rfl,rep.create⟩
  | watch pending k =>
    exact ⟨_,Async.State.subscribe_pending ((rep.cells _).trans pending) k,rep.watch pending k⟩
  | ready settled k =>
    exact ⟨_,Async.State.subscribe_settled ((rep.cells _).trans settled) k,rep.ready settled k⟩
  | first pending ok =>
    exact ⟨_,Async.State.settle_pending ((rep.cells _).trans pending) _ ok,rep.first pending ok⟩
  | repeated settled later =>
    exact ⟨_,Async.State.settle_ignored ((rep.cells _).trans settled) later,rep⟩

/-- A disabled command cannot make an executable transition. Repeated
settlement ignores the later value before testing its supported form. -/
theorem enabled (rep : Represents s m) (h : op.apply s = some t) :
    ∃ n, Action m op n := by
  cases op with
  | alloc => exact ⟨_,.create m⟩
  | on i k =>
    cases found : m.slot i with
    | none =>
      change s.subscribe i k = some t at h
      unfold Async.State.subscribe at h
      rw [rep.cells,found] at h
      cases h
    | some cell =>
      cases cell with
      | pending => exact ⟨_,.watch found k⟩
      | settled => exact ⟨_,.ready found k⟩
  | settle i r =>
    change s.settle i r = some t at h
    unfold Async.State.settle at h
    rw [rep.cells] at h
    cases found : m.slot i with
    | none => rw [found] at h; cases h
    | some cell =>
      cases cell with
      | settled => exact ⟨_,.repeated found r⟩
      | pending ks =>
        cases supported : r.supported with
        | true => exact ⟨_,.first found supported⟩
        | false =>
          rw [found] at h
          change (guard (r.supported = true) >>= fun _ => some (s.notify i ks r)) = some t at h
          rw [supported] at h
          cases h

theorem apply_sound (rep : Represents s m) (h : op.apply s = some t) :
    ∃ n, Action m op n ∧ Represents t n := by
  obtain ⟨n,a⟩ := enabled rep h
  obtain ⟨u,exe,ref⟩ := a.execute rep
  cases Option.some.inj (h.symm.trans exe)
  exact ⟨n,a,ref⟩

theorem Segment.execute (seg : Segment m ops n) (rep : Represents s m) :
    ∃ t, AsyncEdge.issue s ops = some t ∧ Represents t n := by
  induction seg generalizing s with
  | nil => exact ⟨s,rfl,rep⟩
  | cons head _ ih =>
    obtain ⟨u,one,rep'⟩ := head.execute rep
    obtain ⟨v,rest,done⟩ := ih rep'
    refine ⟨v,?_,done⟩
    rw [AsyncEdge.issue,one]
    exact rest

theorem issue_sound (rep : Represents s m) (h : AsyncEdge.issue s ops = some t) :
    ∃ n, Segment m ops n ∧ Represents t n := by
  induction ops generalizing s m with
  | nil => cases h; exact ⟨_,.nil _,rep⟩
  | cons op ops ih =>
    rw [AsyncEdge.issue] at h
    obtain ⟨u,one,rest⟩ := AsyncEdge.bind_some h
    obtain ⟨v,step,rep'⟩ := apply_sound rep one
    obtain ⟨n,effects,post⟩ := ih rep' rest
    exact ⟨_,.cons step effects,post⟩

end JsProof.Test262.PromiseSpec
