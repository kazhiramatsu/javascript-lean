import JModelModuleCycleRoot

/-!
The second request is distinct from the replayed evaluation capability.
A transient unhandled rejection at the latter must be consumed by the
forwarding reaction. The edition agreement requires the stored root.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CycleReentry
open Test262 Test262.DynamicCycle
open CycleVisit (Store)
open CycleJob (next next_iff commit commit_iff deliver deliver_iff)
open CycleRoot (resume resume_iff)
open Flow (Runs)
open Flow.Linear (machine)
open Objects.Assign (bind_some_iff)
variable {s t : Store} {e : Edition} {id : Nat} {v : Vertex} {y : Async.Value}

def retry (e : Edition) : CycleJob.Code Async.Value :=
  .read fun s =>
    (commit fun a => request a .c).bind fun _ =>
      (resume e .c).bind fun i =>
        (commit fun u => forward u i s.tasks.fresh).bind fun _ =>
          (next 0).bind fun _ => deliver .c

theorem retry_iff : Runs machine (retry e) s y t ↔ second e s = some (t,y) := by
  rw [retry,Flow.Runs.read_iff,Flow.Runs.bind_iff,second]
  constructor
  · rintro ⟨_,u,issue,h⟩
    obtain ⟨i,w,staged,h⟩ := Flow.Runs.bind_iff.mp h
    obtain ⟨_,a,sub,h⟩ := Flow.Runs.bind_iff.mp h
    obtain ⟨_,b,send,seen⟩ := Flow.Runs.bind_iff.mp h
    have req := commit_iff.mp issue
    have relay := commit_iff.mp sub
    exact bind_some_iff.mpr ⟨u,req,bind_some_iff.mpr ⟨(i,w),resume_iff.mp staged,
      bind_some_iff.mpr ⟨a,relay,bind_some_iff.mpr ⟨b,next_iff.mp send,deliver_iff.mp seen⟩⟩⟩⟩
  · intro h
    obtain ⟨u,issue,h⟩ := bind_some_iff.mp h
    obtain ⟨⟨i,w⟩,staged,h⟩ := bind_some_iff.mp h
    obtain ⟨a,sub,h⟩ := bind_some_iff.mp h
    obtain ⟨b,send,seen⟩ := bind_some_iff.mp h
    exact ⟨(),u,commit_iff.mpr issue,Flow.Runs.bind_iff.mpr ⟨i,w,resume_iff.mpr staged,
      Flow.Runs.bind_iff.mpr ⟨(),a,commit_iff.mpr sub,
        Flow.Runs.bind_iff.mpr ⟨(),b,next_iff.mpr send,deliver_iff.mpr seen⟩⟩⟩⟩

theorem unique : Runs machine (retry e) (caught id) y t ↔
    t = finalState id ∧ y = .object id := by
  rw [retry_iff,returns_same,Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩,fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩

theorem relay (h : Runs machine (retry e) (caught id) y t) :
    Runs machine (resume e .c) (added id) 9 (replayed id) ∧
    (replayed id).tasks.unhandled = [9] ∧
    Runs machine (commit fun q => forward q 9 8) (replayed id) () (subscribed id) ∧
    (subscribed id).tasks.unhandled = [] ∧ (subscribed id).tasks.queue = [(.publish 8,DynamicCycle.rejected id)] ∧
    t.tasks.lookup 8 = some (.settled (DynamicCycle.rejected id)) ∧ t.tasks.unhandled = [] ∧ t.tasks.queue = [] := by
  rw [(unique.mp h).1]
  have one := reentered e id
  exact ⟨resume_iff.mpr one.fresh,one.transient,commit_iff.mpr one.next,rfl,one.relay,
    one.last,one.finished.2,one.finished.1⟩

theorem boundary {reason : Nat} (done : (s.cell v).status = .done)
    (noneHere : (s.cell v).root = none) (failed : (s.cell v).failure = some reason) :
    (¬ Runs machine (resume .es2025 v) s id t) ∧
      (Runs machine (resume .draft v) s id t ↔ Runs machine (CycleRoot.attach v) s id t) := by
  obtain ⟨old,new⟩ := no_root done noneHere failed
  rw [resume_iff,resume_iff,old,new,Flow.Linear.runs_iff,CycleRoot.attach_eq]
  exact ⟨fun h => (nomatch h),Iff.rfl⟩

end JsProof.JSCert.Registered.CycleReentry
