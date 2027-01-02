import JModelArrayMethods
import ObjectArrayPushPrefix

/-!
A bounded push reserves both the index and length operations, even
when only the first operation is executed. The equivalence for a
positive work count applies to arbitrary array edit requests. A failure
during preparation has zero work and therefore cannot witness it.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayBoundaryVM
open Objects
open Flow
open Flow.EditSchedule (Models Methods)
variable {S : Type} {ops : ArrayEdit.Ops S} {h t : Heap S} {r : ArrayUpdate.Request}
  {out : Outcome S Objects.Value} {n : Nat} {p : ArrayUpdate.Plan}
  {m : Methods S Empty Empty}

def Trace {A : Type} (plan : Linear.Code (Heap S) A) (h : Heap S) (a : A) (t : Heap S) :=
  Flow.VM.Trace Linear.expansion (VM.start plan h) (VM.start (.done a) t)

def Scheduled (m : Methods S Empty Empty) (h : Heap S) (request : ArrayUpdate.Request)
    (out : Outcome S Objects.Value) (work : Nat) :=
  ∃ p u tr, Trace (EditSchedule.plan m request) h (.normal p) u ∧ p.script.length = work ∧
    Trace (EditSchedule.walk m p.script) u tr tr.heap ∧ out = ArrayUpdate.outcome p tr

theorem prepare (ok : Models Linear.machine m ops) :
    Trace (EditSchedule.plan m r) h (.normal p) t ↔
      ArrayUpdate.prepare ops h r = some (.normal p,t) :=
  VM.execution_iff.trans (EditSchedule.plan_iff ok r)

theorem walk {tr : ArrayEdit.Trace S} (ok : Models Linear.machine m ops) :
    Trace (EditSchedule.walk m p.script) h tr tr.heap ↔ ArrayEdit.Steps ops h p.script tr :=
  ⟨fun ran => (EditSchedule.back ok (VM.execution_iff.mp ran)).1,
    fun steps => VM.execution_iff.mpr (EditSchedule.forward ok steps)⟩

theorem scheduled_iff (ok : Models Linear.machine m ops) (positive : 0 < n) :
    Scheduled m h r out n ↔ ArrayUpdate.Executes ops h r out n := by
  constructor
  · rintro ⟨p,u,tr,ready,rfl,steps,rfl⟩
    exact .ready ((prepare ok).mp ready) ((walk ok).mp steps)
  · intro ran
    cases ran with
    | typeError | thrown => cases positive
    | ready init steps =>
      exact ⟨_,_,_,(prepare ok).mpr init,rfl,(walk ok).mpr steps,rfl⟩

theorem Scheduled.limit (ok : Models Linear.machine m ops) (ran : Scheduled m h r out n)
    (positive : 0 < n) {budget : Nat} :
    Trace (EditSchedule.invoke m r budget) h out.1 out.2 ↔ n ≤ budget := by
  constructor
  · intro full
    obtain ⟨p,u,_,plan,size,_⟩ := ran
    exact Nat.le_of_not_lt fun short => EditSchedule.refusal ok (VM.execution_iff.mp plan)
      (size.symm ▸ short) (VM.execution_iff.mp full)
  · exact fun enough => (EditSchedule.invoked ok).mpr
      ⟨n,(scheduled_iff ok positive).mp ran,enough⟩

theorem Scheduled.failed (ok : Models Linear.machine m ops)
    (ran : Scheduled m h r (.typeError,t) n) :
    ∃ p u before a after z,
      Trace (EditSchedule.plan m r) h (.normal p) u ∧ p.script.length = n ∧
      p.script = before ++ a :: after ∧
      Trace (EditSchedule.walk m before) u ⟨.normal (),z,before⟩ z ∧
      Trace (EditSchedule.action m a) z .typeError t := by
  obtain ⟨p,u,⟨status,v,log⟩,plan,size,walked,eq⟩ := ran
  cases status with
  | typeError =>
    cases eq
    obtain ⟨before,a,after,z,shape,_,early,failed⟩ :=
      EditSchedule.committed ok (VM.execution_iff.mp walked) (by intro bad; cases bad)
    exact ⟨p,u,before,a,after,z,plan,size,shape,VM.execution_iff.mpr early,
      VM.execution_iff.mpr failed⟩
  | _ => cases eq

end JsProof.JSCert.Registered.ArrayBoundaryVM
