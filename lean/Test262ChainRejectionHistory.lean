import Test262ChainRejectionJobs

/-! Recover the reaction order and exact budget from the FIFO semantics. Successful assertions and one nullary done callback cannot mask an unhandled rejection. -/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ChainRejection
open GeneratorMeta (V key num ascii str)
open Objects (Object ObjectId Heap)
open Values (Datum)
open AsyncEdge (Op Driver Transition)
open ChainAwait (Store)

open Reactions (Runs)
variable {p : Program} {s t : State} {jobs : List (Async.Job Tag)}

theorem history (steps : Runs (driver p).engine s jobs t) :
    t.data.order = s.data.order ++ jobs.map Prod.fst := by
  induction steps with
  | idle => exact (List.append_nil _).symm
  | @next w v u j js log _ step _ ih =>
    obtain ⟨ops,next⟩ := (AsyncEdge.sent step).1
    change react p w.tasks.fresh w.data j = some (v.data,ops) at next
    have one : v.data.order = w.data.order ++ [j.1] := by
      unfold react at next
      obtain ⟨⟨_,_⟩,_,eq⟩ := Objects.Assign.map_some next
      exact (congrArg (fun x : Data × List (AsyncEdge.Op Tag) => x.1.order) eq).symm
    rw [ih,one,List.append_assoc,List.map_cons]
    rfl

theorem from_start (ok : (driver p).launch = some s) : s.data.order = [] := by
  obtain ⟨ops,first⟩ := (AsyncEdge.sent ok).1
  change launch p = some (s.data,ops) at first
  unfold launch at first
  obtain ⟨⟨_,_⟩,_,step⟩ := AsyncEdge.bind_some first
  obtain ⟨⟨out,_⟩,_,step⟩ := AsyncEdge.bind_some step
  cases out with
  | normal v =>
    cases v with
    | primitive val =>
      obtain ⟨_,_,last⟩ := AsyncEdge.bind_some step
      cases s
      cases last
      rfl
    | _ => cases step
  | _ => cases step

theorem reason (ok : rejected t = true) :
    t.tasks.lookup 6 = some (.settled (.rejected Async.undef)) := by
  unfold rejected at ok
  generalize t.tasks.lookup 6 = r at ok ⊢
  cases r with
  | none => cases ok
  | some pr =>
    cases pr with
    | pending => cases ok
    | settled result =>
      cases result with
      | fulfilled => cases ok
      | rejected v =>
        cases v with
        | scalar x => cases x <;> first | rfl | cases ok
        | _ => cases ok

def Finding (p : Program) : Prop :=
  ∃ s jobs t, (driver p).launch = some s ∧ Runs (driver p).engine s jobs t ∧
    jobs.map Prod.fst = [.a,.d,.x,.y,.e,.done] ∧ t.tasks.queue = [] ∧
    t.data.actual = [p.a,p.d,p.xExpected,p.yExpected,p.e] ∧ t.data.completions = [[]] ∧
    t.data.handles.map Prod.snd = [0,4,6,8] ∧ t.tasks.unhandled = [6] ∧
    t.tasks.lookup 6 = some (.settled (.rejected Async.undef)) ∧
    (∀ fuel, (driver p).run fuel = some t ↔ 6 ≤ fuel) ∧ ¬ (driver p).Passes

theorem sound (ok : check p = true) : Finding p := by
  unfold check at ok
  cases ev : (driver p).run 6 with
  | none => rw [ev] at ok; cases ok
  | some t =>
    rw [ev, Option.any_some, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at ok
    obtain ⟨⟨body,why⟩,unhandled⟩ := ok
    have orphan := of_decide_eq_true unhandled
    unfold passBody at body
    obtain ⟨actual,order,done,ids⟩ := of_decide_eq_true body
    obtain ⟨s,jobs,first,steps,_⟩ := AsyncEdge.Driver.sound ev
    rw [history steps,from_start first,List.nil_append] at order
    refine ⟨s,jobs,t,first,steps,order,steps.empty,actual,done,ids,orphan,reason why,?_,?_⟩
    · intro fuel
      unfold AsyncEdge.Driver.run
      rw [first]
      have n := congrArg List.length order
      rw [List.length_map] at n
      change (driver p).engine.run s fuel = some t ↔ 6 ≤ fuel
      change jobs.length = 6 at n
      rw [← n]
      constructor
      · intro run
        exact (steps.budget fuel).mp ⟨t,run⟩
      · intro le
        obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
        exact steps.replay extra
    · apply AsyncEdge.Driver.refute ev
      intro valid
      exact List.cons_ne_nil _ _ (orphan.symm.trans valid.2)

end JsProof.Test262.ChainRejection
