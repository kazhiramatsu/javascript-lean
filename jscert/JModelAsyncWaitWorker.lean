import JModelAsyncWaitData

/-!
Project a concrete worker program to its report list, exception
history, accesses and final word. The synchronous decimal branch is
unavailable to async workers and to the other layouts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitWorker
open Test262 Test262.AtomicAgent
open Flow.Linear (Code machine insist)
variable {v : View} {async : Bool} {body : Body} {out : Summary} {word : Nat}

def work (async : Bool) (v : View) : Body → Code Nat Summary
  | .leave => .done ⟨[],[],[]⟩
  | .store => AsyncWaitData.store v
  | .fractional =>
    insist (decide (v = .cells ∧ async = false)) AsyncWaitData.fractional
  | .raises env p q =>
    (AsyncWaitCatch.caught async v env p).bind fun a =>
      (AsyncWaitCatch.caught async v env q).bind fun b =>
        .done ⟨[a.report,b.report],[],[a,b]⟩

def result : Body → Nat
  | .store => 42
  | _ => 0

theorem work_iff : Flow.Runs machine (work async v body) 0 out word ↔
    Executed async v body out ∧ result body = word := by
  constructor
  · intro h
    cases body with
    | leave =>
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp h
      exact ⟨.leave,rfl⟩
    | store =>
      obtain ⟨rfl,rfl⟩ := (AsyncWaitData.unique (AsyncWaitData.stored v)).mp h
      exact ⟨.write (stored v).1 (mismatch v _).2 (spelled v),rfl⟩
    | fractional =>
      obtain ⟨allowed,ran⟩ := AsyncWaitInput.guard_iff.mp h
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true allowed
      obtain ⟨rfl,rfl⟩ := (AsyncWaitData.unique AsyncWaitData.decimal).mp ran
      exact ⟨.decimal converted.1 converted.2.1 (mismatches _).1 (mismatches _).2,rfl⟩
    | raises =>
      obtain ⟨a,u,first,rest⟩ := Flow.Runs.bind_iff.mp h
      obtain ⟨b,t,second,last⟩ := Flow.Runs.bind_iff.mp rest
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp last
      obtain ⟨left,rfl⟩ := AsyncWaitCatch.caught_iff.mp first
      obtain ⟨right,rfl⟩ := AsyncWaitCatch.caught_iff.mp second
      exact ⟨.faults left right,rfl⟩
  · rintro ⟨h,rfl⟩
    cases h with
    | leave => exact .done
    | write => exact AsyncWaitData.stored _
    | decimal => exact AsyncWaitInput.guard_iff.mpr ⟨rfl,AsyncWaitData.decimal⟩
    | faults one two =>
      exact Flow.Runs.bind_iff.mpr ⟨_,_,AsyncWaitCatch.caught_iff.mpr ⟨one,rfl⟩,
        Flow.Runs.bind_iff.mpr ⟨_,_,AsyncWaitCatch.caught_iff.mpr ⟨two,rfl⟩,.done⟩⟩

theorem serial (h : Flow.Runs machine (work async v body) 0 out word) (little : Bool) :
    ∃ k, AtomicCell.Serial v.format (v.data little) out.accesses Objects.DataViews.zeros k ∧
      Ordered out.accesses ∧ (v.data little).read k = word := by
  obtain ⟨ran,rfl⟩ := work_iff.mp h
  have empty : ∀ view : View, (view.data little).read Objects.DataViews.zeros = 0 :=
    fun _ => Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  cases ran with
  | leave | faults => exact ⟨_,.nil,fun _ bad => (by cases bad),empty _⟩
  | write => exact ⟨_,(changed _ little).1,(stored _).2.2,(changed _ little).2⟩
  | decimal => exact ⟨_,(untouched little).1,(untouched little).2,empty _⟩

end JsProof.JSCert.Registered.AsyncWaitWorker
