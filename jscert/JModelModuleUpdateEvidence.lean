import JModelModuleUpdateSchedule

/-!
Recover the comparison witnesses from the actual namespace reads. A
single successful schedule with distinct values suffices for every
ordering of the two settlement and registration pairs. No execution
certificate for future schedules is required as an input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.UpdateEvidence
open Test262 Test262.DynamicUpdate
open UpdateOpen UpdateProvider UpdateConsumer UpdateSchedule
open DynamicAwaitLiteral (result)
variable {q : DynamicUpdate.Program} {p : Provider} {c : Consumer} {s : First} {u : Last}
  {l r : Bool} {out : Snapshot}

theorem compared {db owner key locals x y}
    (left : Member db owner key locals (.scalar x))
    (right : Member db owner key locals (.scalar y)) : Harness.same x y = true := by
  have eq := (member_iff.mp left).symm.trans (member_iff.mp right)
  cases eq
  exact (Harness.same_iff _ _).mpr rfl

theorem observed (h : Schedule q p c l r out) (change : p.initial ≠ c.argument) :
    Accepted q p c out.first out.second := by
  obtain ⟨_,_,_,_,_,_,first,_,old,_,second,_,now,value,_⟩ := h
  have stored := store first second
  have returned := second
  obtain ⟨_,_,_,_,_,_,read⟩ := returned
  exact ⟨launched_iff.mp first,changed_iff.mp second,compared (access first).2.2 old,
    compared stored.2.2.2 now,compared read value,change⟩

theorem identify (h : Accepted q p c s u) (ran : Schedule q p c l r out) :
    out.first = s ∧ out.second = u := by
  obtain ⟨_,_,_,_,_,_,first,_,_,_,second,_⟩ := ran
  have eq := Option.some.inj ((launched_iff.mp first).symm.trans h.setup)
  rw [eq] at second
  exact ⟨eq,Option.some.inj ((changed_iff.mp second).symm.trans h.call)⟩

theorem trace (h : Schedule q p c l r out) (change : p.initial ≠ c.argument) :
    Sequence q p c l r out := by
  obtain ⟨t,ran,ok⟩ := (observed h change).completed l r
  have eq := Option.some.inj (ran.symm.trans (forward h))
  subst t
  exact ok

theorem pending (h : Schedule q p c l r out) (change : p.initial ≠ c.argument) :
    ∃ b, UpdateReply.Reply (request {} q.path) 0 l (result 0) (result 0) b ∧
      b.requests = [⟨0,.literal q.path,q.path,[]⟩] ∧
      UpdateReply.Enter p out.first b 1 (request b p.path) ∧
      (request b p.path).tasks.lookup 1 = some (.pending []) ∧
      UpdateReply.Reply (request b p.path) 1 r (result 1) (result 1) out.calls := by
  obtain ⟨b,one,_,req,entered,pend,two,_⟩ := (trace h change).deferred
  exact ⟨b,UpdateReply.reply_iff.mpr one,req,UpdateReply.enter_iff.mpr entered,
    pend,UpdateReply.reply_iff.mpr two⟩

theorem all (h : Schedule q p c l r out) (change : p.initial ≠ c.argument)
    (left right : Bool) :
    ∃ next, Schedule q p c left right next ∧ next.first = out.first ∧ next.second = out.second ∧
      next.calls.tasks.lookup 0 = some (.settled (result 0)) ∧
      next.calls.tasks.lookup 1 = some (.settled (result 1)) ∧
      next.calls.tasks.unhandled = [] ∧ next.calls.tasks.queue = [] := by
  have ok := observed h change
  obtain ⟨next,run,seen⟩ := ok.completed left right
  have another := backward run
  have same := identify ok another
  exact ⟨next,another,same.1,same.2,seen.handled.2⟩

end JsProof.JSCert.Registered.UpdateEvidence
