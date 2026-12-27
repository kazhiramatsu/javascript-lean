import Test262AsyncYieldFlowEngine

/-!
Every accepted Script has a complete queue derivation. The executable bound is exact. A separate job projection theorem connects the reported event order to the actual FIFO history and terminal responses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldFlow
abbrev Executed (p : Program) (s : World) (js : List Job) (t : World) :=
  AsyncEdge.Execution (driver p) s js t

theorem initial {p : Program} {s : Log} {ops : Ops} (h : start p = some (s,ops)) :
    p.clients.length = (replies p.body).length ∧ s.path = [] := by
  unfold start at h
  cases ok : p.clients.length == (replies p.body).length with
  | false => rw [ok] at h; cases h
  | true => rw [ok] at h; cases h; exact ⟨Nat.eq_of_beq_eq_true ok,rfl⟩

theorem step_mark {fresh x j y ops} (h : handle fresh x j = some (y,ops)) :
    y.path = x.path ++ [mark j] := by
  rw [handle] at h
  cases step : dispatch fresh x j with
  | none => rw [step] at h; cases h
  | some pair =>
    obtain ⟨st,commands⟩ := pair
    rw [step] at h
    cases h
    rfl

theorem execution {p s js t} (h : Executed p s js t) :
    js.map mark = order p.body ∧
    t.data.delivered = replies p.body ∧ t.data.observed = replies p.body ∧
    t.data.done = [undef] ∧ t.data.suspended = suspended p.body ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] := by
  have post := h.post (fun _ => True) Log.path mark
    (fun _ _ h => ⟨trivial,(initial h).2⟩)
    (fun _ _ _ _ _ h _ => ⟨trivial,step_mark h⟩)
  have hOk : accepts p.body t.data = true := h.accepted.1
  rw [accepts] at hOk
  obtain ⟨done,delivered,observed,held,events⟩ := of_decide_eq_true hOk
  exact ⟨post.2.symm.trans events,delivered,observed,done,held,h.steps.empty,h.accepted.2⟩

theorem job_count {p s js t} (h : Executed p s js t) :
    js.length = budget p := by
  obtain ⟨ops,launch⟩ := (AsyncEdge.sent h.start).1
  have size := (initial launch).1
  have len := congrArg List.length (execution h).1
  rw [List.length_map,order_length] at len
  rw [budget,size]
  exact len

theorem exact_fuel {p s js t} (h : Executed p s js t) (n : Nat) :
    (driver p).run n = some t ↔ budget p ≤ n := by
  rw [h.replay,job_count h]

theorem check_iff {p : Program} {ctor : Bool} :
    check ctor p = true ↔ helper p.body = ctor ∧ (driver p).Passes := by
  rw [check,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨h.1,AsyncEdge.Driver.checked h.2⟩
  · rintro ⟨flag,s,js,t,h⟩
    refine ⟨flag,?_⟩
    have eq := (exact_fuel h (budget p)).mpr (Nat.le_refl _)
    rw [AsyncEdge.Driver.check,eq,Option.any_some]
    exact decide_eq_true h.accepted

end JsProof.Test262.AsyncYieldFlow
