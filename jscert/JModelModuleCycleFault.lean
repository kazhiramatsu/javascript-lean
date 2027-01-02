import JModelModuleCycleVisit
import JModelModuleFailureRead

/-!
Allocate a single Error after the two successful bodies. B's resumption,
the rejection of its parents and the top-level publication precede the
catch. The constructor acts on the Error heap rather than the job table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CycleFault
open Test262 Test262.DynamicCycle
open CycleVisit (Store prepare prepare_iff pair pair_iff)
open CycleJob (next next_iff deliver deliver_iff)
open DynamicErrored (cause)
open Flow (Runs)
open Flow.Linear (machine)
open Objects.Assign (bind_some_iff)
variable {s t : Store} {msg : Values.Text} {f : DynamicErrored.Failure} {x : Async.Value}

theorem create_iff :
    Runs machine (FailureRead.construct msg) (DynamicErrored.initial,{}) f.reason (f.heap,{}) ↔
      DynamicErrored.raise DynamicErrored.initial msg = some f := by
  rw [FailureRead.construct_iff,(DynamicErrored.created msg).step]
  exact ⟨fun h => by cases h; rfl,fun h => (Option.some.inj h).symm⟩

def First (s : Store) (msg : Values.Text) (f : DynamicErrored.Failure) (t : Store) (x : Async.Value) :=
  ∃ u v w, Runs machine prepare s () u ∧
    Runs machine (FailureRead.construct msg) (DynamicErrored.initial,{}) f.reason (f.heap,{}) ∧
    Runs machine (pair f.reason) u () v ∧ Runs machine (next f.reason) v () w ∧
    Runs machine (deliver .entry) w x t

theorem first_iff : First s msg f t x ↔ initialImport msg = some (f,t,x) := by
  unfold initialImport
  constructor
  · rintro ⟨u,v,w,ready,made,failed,sent,heard⟩
    obtain ⟨body,resume,release⟩ := pair_iff.mp failed
    refine bind_some_iff.mpr ⟨_,prepare_iff.mp ready,?_⟩
    refine bind_some_iff.mpr ⟨_,create_iff.mp made,?_⟩
    refine bind_some_iff.mpr ⟨_,resume,?_⟩
    refine bind_some_iff.mpr ⟨_,release,?_⟩
    refine bind_some_iff.mpr ⟨_,next_iff.mp sent,?_⟩
    exact bind_some_iff.mpr ⟨_,deliver_iff.mp heard,rfl⟩
  · intro h
    obtain ⟨u,ready,h⟩ := bind_some_iff.mp h
    obtain ⟨_,made,h⟩ := bind_some_iff.mp h
    obtain ⟨body,resume,h⟩ := bind_some_iff.mp h
    obtain ⟨v,release,h⟩ := bind_some_iff.mp h
    obtain ⟨w,sent,h⟩ := bind_some_iff.mp h
    obtain ⟨⟨_,_⟩,heard,h⟩ := bind_some_iff.mp h
    cases h
    exact ⟨u,v,w,prepare_iff.mpr ready,create_iff.mpr made,pair_iff.mpr ⟨body,resume,release⟩,
      next_iff.mpr sent,deliver_iff.mpr heard⟩

theorem caught_iff : First s msg f t x ↔ f = cause msg ∧ t = caught 11 ∧ x = .object 11 := by
  rw [first_iff,thrown,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a.symm,b.symm,c.symm⟩,fun ⟨a,b,c⟩ => ⟨a.symm,b.symm,c.symm⟩⟩

theorem failed (h : First s msg f t x) :
    Stopped 11 t ∧ (t.cell .c).failure = none ∧ (t.cell .b).failure = some 11 ∧
    (t.cell .c).root = some .b ∧ t.skipped = [.entry] := by
  rw [(caught_iff.mp h).2.1]
  have post := stopped 11
  exact ⟨post,post.successC,post.rejectedB,post.separated.2.1,post.deduplicated⟩

end JsProof.JSCert.Registered.CycleFault
