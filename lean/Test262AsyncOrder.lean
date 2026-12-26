
import Test262AsyncHost

/- Laws for the observable boundaries of an async invocation, await, finally,
reaction propagation and the Test262 host. None of these require a fuel cap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async
open Values

theorem segment_pause (f : Frame) (s : Runtime) (mode : Mode) (input : Start)
    (rest : List Instruction) :
    execute f s (.pause mode input :: rest) = suspend f s mode input rest := rfl

theorem segment_done_before_pause (f : Frame) (s : Runtime) (d : Datum)
    (mode : Mode) (input : Start) (rest : List Instruction) :
    execute f s (.effect (.report (.lit d)) :: .pause mode input :: rest) =
      suspend f (s.report (.scalar d)) mode input rest := rfl

theorem await_settled {f : Frame} {s t : Runtime} {id : Nat} {r : Outcome}
    {input : Start} (mode : Mode) (rest : List Instruction)
    (begin : start s f.arg input = some (id,t))
    (ready : t.promises.lookup id = some (.settled r)) :
    ∃ u, suspend f s mode input rest = some u ∧
      u.promises.queue = t.promises.queue ++ [(.resume f mode rest,r)] ∧
      u.reports = t.reports ∧ u.trace = t.trace ++ [.pause f.dest id] := by
  unfold suspend
  rw [begin]
  change (∃ u, (t.push (.pause f.dest id)).subscribe id (.resume f mode rest) = some u ∧ _)
  unfold Runtime.subscribe
  change (∃ u, (t.promises.subscribe id (.resume f mode rest) >>=
    fun ps => some { (t.push (.pause f.dest id)) with promises := ps }) = some u ∧ _)
  rw [State.subscribe_settled ready]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem await_pending {f : Frame} {s t : Runtime} {id : Nat} {ks : List Reaction}
    {input : Start} (mode : Mode) (rest : List Instruction)
    (begin : start s f.arg input = some (id,t))
    (waiting : t.promises.lookup id = some (.pending ks)) :
    ∃ u, suspend f s mode input rest = some u ∧
      u.promises.queue = t.promises.queue ∧
      u.promises.lookup id = some (.pending (ks ++ [.resume f mode rest])) ∧
      u.reports = t.reports := by
  unfold suspend
  rw [begin]
  change (∃ u, (t.push (.pause f.dest id)).subscribe id (.resume f mode rest) = some u ∧ _)
  unfold Runtime.subscribe
  change (∃ u, (t.promises.subscribe id (.resume f mode rest) >>=
    fun ps => some { (t.push (.pause f.dest id)) with promises := ps }) = some u ∧ _)
  rw [State.subscribe_pending waiting]
  exact ⟨_,rfl,rfl,t.promises.put_here _ _,rfl⟩

theorem await_scalar (f : Frame) (s : Runtime) (mode : Mode)
    (rest : List Instruction) (d : Datum) :
    ∃ u, execute f s (.pause mode (.resolve (.lit d)) :: rest) = some u ∧
      u.promises.queue = s.promises.queue ++ [(.resume f mode rest,.fulfilled (.scalar d))] ∧
      u.reports = s.reports := by
  let id := s.promises.fresh
  let r := Outcome.fulfilled (.scalar d)
  let t := { s with promises := s.promises.alloc.notify id [] r }
  have invoked : start s f.arg (.resolve (.lit d)) = some (id,t) := by
    have settled : s.alloc.settle id r = some t := by
      change (s.promises.alloc.settle id r >>= fun ps => some { s.alloc with promises := ps }) = _
      rw [State.settle_pending s.promises.allocated r rfl]
      rfl
    change (s.alloc.settle id r >>= fun u => some (id,u)) = _
    rw [settled]
    rfl
  have ready : t.promises.lookup id = some (.settled r) := s.promises.alloc.put_here id _
  obtain ⟨u,h,q,rep,_⟩ := await_settled mode rest invoked ready
  refine ⟨u,h,?_,rep⟩
  change u.promises.queue = (s.promises.queue ++ [(.resume f mode rest,r)])
  rw [q]
  change (s.promises.queue ++ []) ++ _ = _
  rw [List.append_nil]

theorem await_rejection (f : Frame) (s : Runtime) (mode : Mode)
    (rest : List Instruction) (reason : Value) :
    resume f s mode rest (.rejected reason) =
      complete f s (.finish (.rejected reason)) := rfl

theorem finally_preserves {f : Frame} {s t : Runtime} {code : List Instruction}
    {r : Outcome} (cleanup : f.cleanup = some code)
    (normal : segment f.arg r s code = some (.finish r,t)) :
    complete f s (.finish r) = t.settle f.dest r := by
  rw [complete,cleanup]
  change (segment f.arg r s code >>= _) = _
  rw [normal]
  rfl

theorem finally_overrides {f : Frame} {s t : Runtime} {code : List Instruction}
    {prior next : Outcome} (cleanup : f.cleanup = some code)
    (abrupt : segment f.arg prior s code = some (.finish next,t)) :
    complete f s (.finish prior) = t.settle f.dest next := by
  rw [complete,cleanup]
  change (segment f.arg prior s code >>= _) = _
  rw [abrupt]
  rfl

theorem finally_suspends {f : Frame} {s t : Runtime} {code : List Instruction}
    {prior : Outcome} {mode : Mode} {input : Start} {rest : List Instruction}
    (cleanup : f.cleanup = some code)
    (paused : segment f.arg prior s code = some (.suspend mode input rest,t)) :
    complete f s (.finish prior) =
      suspend { f with cleanup := none, fallback := prior } t mode input rest := by
  rw [complete,cleanup]
  change (segment f.arg prior s code >>= _) = _
  rw [paused]
  rfl

theorem no_handler_preserves (s : Runtime) (id : Nat) (r : Outcome) (v : Value) :
    handle id s r v .absent = s.settle id r := rfl

theorem done_observes_argument (s : Runtime) (id : Nat) (r : Outcome) (v : Value) :
    handle id s r v .done = (s.report v).settle id unitResult := rfl

theorem normal_without_done {s : Runtime} (none : s.reports = []) :
    ¬ Accepted .normal s := by
  intro ok
  have len := ok.one_done
  rw [none] at len
  cases len

theorem duplicate_not_accepted {m : Main} {s : Runtime} {v w : Value} {tail : List Value}
    (reports : s.reports = v :: w :: tail) : ¬ Accepted m s := by
  intro ok
  have len := ok.one_done
  rw [reports] at len
  cases len

theorem truthy_not_accepted {m : Main} {s : Runtime} {v : Value}
    (reports : s.reports = [v]) (bad : v.truth = true) : ¬ Accepted m s := by
  rintro ⟨_,_,_,_,x,r,f⟩
  rw [reports] at r
  cases r
  cases bad.symm.trans f

end JsProof.Test262.Async
