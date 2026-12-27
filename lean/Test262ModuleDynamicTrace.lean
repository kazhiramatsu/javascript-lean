import Test262ModuleDynamicJobs

/-!
A fuel-free trace through the reaction jobs. Success requires the exact
reason in both capabilities, one true assertion, the expected resumptions,
a single successful report and no unhandled rejection. The paired negative
probe instead requires the thrown Test262Error at the rejection callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic
open Values

open Objects

inductive Drives (p : Program) (c : Cause) : State → State → Prop where
  | stop : s.engine.queue = [] → Drives p c s s
  | step : s.engine.queue = job :: rest → react p c (pop s rest) job = some t →
      Drives p c t last → Drives p c s last

theorem driven {p c fuel s last} (ok : run p c fuel s = some last) : Drives p c s last := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [run] at ok
    cases picked : s.engine.queue with
    | nil =>
      rw [picked] at ok
      cases ok
      exact .stop picked
    | cons job rest =>
      rw [picked] at ok
      obtain ⟨t,step,more⟩ := Assign.bind_some_iff.mp ok
      exact .step picked step (ih more)

theorem Drives.unique {p c s a b} (x : Drives p c s a) (y : Drives p c s b) : a = b := by
  induction x generalizing b with
  | stop left =>
    cases y with
    | stop => rfl
    | step right _ _ => cases left.symm.trans right
  | step left act _ ih =>
    cases y with
    | stop right => cases left.symm.trans right
    | step right act' more =>
      cases left.symm.trans right
      cases Option.some.inj (act.symm.trans act')
      exact ih more

theorem Drives.stops {p c s a} (h : Drives p c s a) : a.engine.queue = [] := by
  induction h with
  | stop h => exact h
  | step _ _ _ ih => exact ih

def settled (s : State) (id : Nat) (v : Async.Outcome) : Bool :=
  match s.engine.lookup id with
  | some (.settled result) => decide (result = v)
  | _ => false

theorem settled_result {s id v} (h : settled s id v = true) :
    s.engine.lookup id = some (.settled v) := by
  unfold settled at h
  split at h
  next r eq =>
    cases of_decide_eq_true h
    exact eq
  next => contradiction

def resumptions (frame : Frame) (c : Cause) : List Async.Outcome :=
  match frame with
  | .outside .. => [.rejected c.reason]
  | .inside true _ => [returned]
  | _ => []

def observed (p : Program) (c : Cause) (b : Bool) (s : State) : Bool :=
  let ids := layout p.frame
  let result := if b then returned else assertionFailed
  decide (s.assertions = [(c.reason,b)]) &&
  decide (s.reports = [result]) &&
  decide (s.resumed = resumptions p.frame c) &&
  s.engine.unhandled.isEmpty &&
  settled s ids.source (.rejected c.reason) &&
  settled s ids.watched (.rejected c.reason) &&
  settled s ids.caught result &&
  settled s ids.reported returned &&
  (match p.frame with
   | .inside .. => settled s 0 returned
   | _ => true)

structure Delivered (p : Program) (c : Cause) (s : State) : Prop where
  assertion : s.assertions = [(c.reason,true)]
  reports : s.reports = [returned]
  suspensions : s.resumed = resumptions p.frame c
  handled : s.engine.unhandled = []
  source : s.engine.lookup (layout p.frame).source = some (.settled (.rejected c.reason))
  watched : s.engine.lookup (layout p.frame).watched = some (.settled (.rejected c.reason))
  caught : s.engine.lookup (layout p.frame).caught = some (.settled returned)
  reported : s.engine.lookup (layout p.frame).reported = some (.settled returned)
  outer : ∀ waits ret, p.frame = .inside waits ret →
    s.engine.lookup 0 = some (.settled returned)

theorem delivered {p c s} (ok : observed p c true s = true) : Delivered p c s := by
  simp only [observed,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,r⟩,u⟩,i⟩,x⟩,y⟩,z⟩,f⟩ := ok
  refine ⟨of_decide_eq_true a,of_decide_eq_true b,of_decide_eq_true r,
    List.isEmpty_iff.mp u,settled_result i,settled_result x,settled_result y,
    settled_result z,?_⟩
  intro waits ret inside
  rw [inside] at f
  exact settled_result f

end JsProof.Test262.ModuleDynamic
