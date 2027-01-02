import JModelModuleUpdateReply
import JModelModuleUpdateConsumer
import JModelModuleFailureNotice

/-!
The first namespace read precedes allocation of the second promise. The
captured write takes place after that allocation, before the second
reply. Both later reads use the new environments. The asyncTest report
comes from a separate listener.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.UpdateSchedule
open Test262 Test262.DynamicUpdate
open UpdateOpen UpdateProvider UpdateConsumer UpdateReply
open DynamicAwaitLiteral (result)
open Flow (Runs)
open Flow.Linear (machine)
open Objects.Assign (bind_some_iff)
variable {db : Modules.Table} {owner key : String} {locals : ModuleLive.Env}
  {expected : Values.Datum} {q : DynamicUpdate.Program} {p : Provider} {c : Consumer}
  {l r : Bool} {out : Snapshot}

theorem compare_iff : Member db owner key locals (.scalar expected) ↔
    agrees expected (ModuleLive.member db locals key (.space owner)) = true := by
  rw [member_iff]
  cases ModuleLive.member db locals key (.space owner) with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some y =>
    cases y with
    | raised => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
    | value v =>
      cases v with
      | scalar x =>
        rw [agrees,Harness.same_iff]
        exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩
      | _ => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩

def Schedule (q : DynamicUpdate.Program) (p : Provider) (c : Consumer) (l r : Bool) (out : Snapshot) :=
  ∃ i a b j d,
    Request {} q.path i a ∧ Launched p out.first ∧
    Reply a i l (result 0) (result 0) b ∧
    Member p.db p.name p.field out.first.locals (.scalar q.before) ∧
    Enter p out.first b j d ∧ Changed out.first c out.second ∧
    Reply d j r (result 1) (result 1) out.calls ∧
    Member p.db p.name p.field out.second.first (.scalar q.after) ∧
    Member c.db c.name "default" out.second.second (.scalar q.result) ∧
    Runs machine FailureNotice.finish {} out.notices out.listener ∧
    out.main = .scalar .undef

theorem forward (h : Schedule q p c l r out) : run q p c l r = some out := by
  obtain ⟨i,a,b,j,d,req,first,one,old,enter,second,two,latest,returned,notice,value⟩ := h
  unfold run
  refine bind_some_iff.mpr ⟨_,request_iff.mp req,?_⟩
  refine bind_some_iff.mpr ⟨_,launched_iff.mp first,?_⟩
  refine bind_some_iff.mpr ⟨_,reply_iff.mp one,?_⟩
  refine bind_some_iff.mpr ⟨(),by rw [compare_iff.mp old];rfl,?_⟩
  refine bind_some_iff.mpr ⟨_,enter_iff.mp enter,?_⟩
  refine bind_some_iff.mpr ⟨_,changed_iff.mp second,?_⟩
  refine bind_some_iff.mpr ⟨_,reply_iff.mp two,?_⟩
  refine bind_some_iff.mpr ⟨(),by rw [compare_iff.mp latest];rfl,?_⟩
  refine bind_some_iff.mpr ⟨(),by rw [compare_iff.mp returned];rfl,?_⟩
  refine bind_some_iff.mpr ⟨_,FailureNotice.finish_iff.mp notice,?_⟩
  rw [← value]
  rfl

theorem backward (h : run q p c l r = some out) : Schedule q p c l r out := by
  unfold run at h
  obtain ⟨⟨i,a⟩,req,h⟩ := bind_some_iff.mp h
  obtain ⟨_,first,h⟩ := bind_some_iff.mp h
  obtain ⟨⟨b,one⟩,left,h⟩ := bind_some_iff.mp h
  match one with
  | .rejected _ | .fulfilled (.scalar _) | .fulfilled (.object (_+1)) => cases h
  | .fulfilled (.object 0) =>
    obtain ⟨_,old,h⟩ := bind_some_iff.mp h
    obtain ⟨⟨j,d⟩,enter,h⟩ := bind_some_iff.mp h
    obtain ⟨_,last,h⟩ := bind_some_iff.mp h
    obtain ⟨⟨_,two⟩,right,h⟩ := bind_some_iff.mp h
    match two with
    | .rejected _ | .fulfilled (.scalar _) | .fulfilled (.object 0)
    | .fulfilled (.object (_+2)) => cases h
    | .fulfilled (.object 1) =>
      obtain ⟨_,current,h⟩ := bind_some_iff.mp h
      obtain ⟨_,returned,h⟩ := bind_some_iff.mp h
      obtain ⟨⟨_,_⟩,notice,h⟩ := bind_some_iff.mp h
      cases h
      exact ⟨i,a,b,j,d,request_iff.mpr req,launched_iff.mpr first,reply_iff.mpr left,
        compare_iff.mpr (DynamicArgument.guard_ok old),enter_iff.mpr enter,changed_iff.mpr last,
        reply_iff.mpr right,compare_iff.mpr (DynamicArgument.guard_ok current),
        compare_iff.mpr (DynamicArgument.guard_ok returned),FailureNotice.finish_iff.mpr notice,rfl⟩

theorem schedule_iff : Schedule q p c l r out ↔ run q p c l r = some out :=
  ⟨forward,backward⟩

end JsProof.JSCert.Registered.UpdateSchedule
