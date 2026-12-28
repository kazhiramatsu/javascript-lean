import Test262AsyncRelationBrandQueue

/-!
Reactions share one FIFO. Failed comparisons reject their downstream capabilities and propagate to the rejection arm of $DONE. The second call happens only after a successful first comparison. The await job for that call is ahead of the assimilation job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncRelationBrand
open AsyncPrivateCall (Ledger Role Task Stage undef)
open Async (Outcome)
open Reactions

abbrev Plan := Observation × List Order

def compare (p : Program) (fresh : Nat) (d : Observation) (who : Role)
    (target : Nat) : Outcome → Option Plan
  | .rejected e => some (d,[.settle target (.rejected e)])
  | .fulfilled (.scalar (.flag b)) => do
    let seen := {d with checks := d.checks ++ [b]}
    let first := who == .first
    let expected := if first then p.firstExpected else p.secondExpected
    if !(Harness.same (.flag b) (.flag expected)) then
      pure (seen,[.settle target (.rejected (.testError target))])
    else if first then do
      let (i,s) ← prepare d.scope p.second
      pure ({seen with scope := s},[.invoke .second i,.offer target fresh])
    else pure (seen,[.settle target undef])
  | _ => none

def plan (p : Program) (fresh : Nat) (d : Observation) : Async.Job Task → Option Plan
  | (.unwrap _ target,.fulfilled (.object i)) => do
    let b ← resume d.scope i
    pure (d,[.settle target (.fulfilled (.scalar (.flag b)))])
  | (.compare who _ target,r) => compare p fresh d who target r
  | (.assimilate target,.fulfilled (.promise inner)) => some (d,[.attach target inner])
  | (.forward target ignored,r) => some (d,[.settle target r,.settle ignored undef])
  | (.report target,r) => some ({d with reports := d.reports ++ [r]},[.settle target undef])
  | _ => none

def handle (p : Program) (w : World) (j : Async.Job Task) : Option World := do
  let (d,orders) ← plan p w.tasks.fresh w.data j
  pure ⟨d,← issue w.tasks orders⟩

def engine (p : Program) : Engine World (Async.Job Task) :=
  ⟨fun w => w.tasks.queue,AsyncEdge.pop,handle p⟩

theorem dispatch {p w j v} : handle p w j = some v ↔
    ∃ orders, plan p w.tasks.fresh w.data j = some (v.data,orders) ∧
      issue w.tasks orders = some v.tasks := by
  constructor
  · intro ok
    obtain ⟨⟨d,os⟩,command,ok⟩ := AsyncEdge.bind_some ok
    obtain ⟨_,run,ok⟩ := AsyncEdge.bind_some ok
    cases ok
    exact ⟨os,command,run⟩
  · rintro ⟨os,command,run⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,command,Objects.Assign.bind_some_iff.mpr
      ⟨_,run,rfl⟩⟩

theorem fifo {p w js v} (ok : Runs (engine p) w js v) :
    ∃ added, js = w.tasks.queue ++ added ∧ Async.Change w.tasks v.tasks added := by
  apply Async.change_history (fun x => x.tasks) (fun _ => rfl) _ ok
  intro s t j tail q step
  obtain ⟨_,_,applied⟩ := dispatch.mp step
  have during : (AsyncEdge.pop s).tasks = {s.tasks with queue := tail} := by
    change s.tasks.queue = _ at q
    change {s.tasks with queue := s.tasks.queue.tail} = _
    rw [q]
    rfl
  rw [← during]
  exact issued applied

theorem after_await {p w who target i v}
    (ok : handle p w (.unwrap who target,.fulfilled (.object i)) = some v) :
    v.data = w.data ∧ ∃ b, RelationBrand.Checked w.data.scope.heap i (gate w.data.scope) b ∧
      AsyncPrivateCall.complete w.tasks target (.fulfilled (.scalar (.flag b))) = some v.tasks := by
  obtain ⟨d,t⟩ := v
  obtain ⟨_,command,applied⟩ := dispatch.mp ok
  obtain ⟨b,checked,command⟩ := AsyncEdge.bind_some command
  cases command
  obtain ⟨_,settled,res⟩ := AsyncEdge.bind_some applied
  cases res
  exact ⟨rfl,b,RelationBrand.membership_iff.mp checked,settled⟩

theorem returned {p w req target b v} (same : p.firstExpected = b)
    (ok : handle p w (.compare .first req target,.fulfilled (.scalar (.flag b))) = some v) :
    v.data.checks = w.data.checks ++ [b] ∧
    ∃ i, Ready w.data.scope p.second i v.data.scope ∧
      v.tasks.queue = w.tasks.queue ++
        [(.unwrap .second w.tasks.fresh,.fulfilled (.object i)),offer target w.tasks.fresh] := by
  obtain ⟨d,t⟩ := v
  obtain ⟨orders,command,applied⟩ := dispatch.mp ok
  have test : Harness.same (.flag b) (.flag p.firstExpected) = true :=
    (Harness.same_iff _ _).mpr (by rw [same])
  rw [plan,compare] at command
  simp only [show (Role.first == Role.first) = true from rfl,ite_true,test,Bool.not_true,
    Bool.false_eq_true,ite_false] at command
  obtain ⟨⟨i,s⟩,made,command⟩ := AsyncEdge.bind_some command
  cases command
  obtain ⟨u,invoked,applied⟩ := AsyncEdge.bind_some applied
  obtain ⟨t,init,_,_,queued,_,_⟩ := started .second i w.tasks
  rw [applyOrder,init] at invoked
  cases invoked
  obtain ⟨_,enqueued,res⟩ := AsyncEdge.bind_some applied
  cases res
  obtain ⟨_,_,enqueued⟩ := AsyncEdge.bind_some enqueued
  obtain ⟨state,_,enqueued⟩ := AsyncEdge.bind_some enqueued
  cases state <;> cases enqueued
  refine ⟨rfl,i,prepare_iff.mp made,?_⟩
  change (_ ++ [offer target w.tasks.fresh]) = _
  rw [queued,List.append_assoc]
  rfl

end JsProof.Test262.AsyncRelationBrand
