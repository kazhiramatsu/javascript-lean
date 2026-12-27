import Test262AsyncForbiddenLaunch

/-!
The static criterion is equivalent to successful execution in every
allowed sloppy helper world. A specific configurable descriptor detects
a failed check, with either an error report followed by undefined or a
single error report after the asynchronous comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncForbidden
open Classes.Restricted (Own alternative alternative_allowed)
open Reactions (Runs)

variable {p : Program} {h : Own}

theorem Safe.run_iff (ok : Safe p) {n f o w} :
    p.run h n = some (f,o,w) ↔
      2 ≤ n ∧ f = p.after h ∧ o = p.observation h ∧ w = p.done h := by
  constructor
  · intro run
    have enough : 2 ≤ n := by
      rw [Program.run,ok.launched h] at run
      change ((machine (p.compared h)).run
        (opened p.target.generator (p.bodyOK h)) n >>= _) = _ at run
      cases step : (machine (p.compared h)).run (opened p.target.generator (p.bodyOK h)) n with
      | none => rw [step] at run; cases run
      | some t => exact (budget _ _ _ _).mp ⟨t,step⟩
    have same := Option.some.inj (run.symm.trans ((ok.executed h n).mpr enough))
    cases same
    exact ⟨enough,rfl,rfl,rfl⟩
  · rintro ⟨enough,rfl,rfl,rfl⟩
    exact (ok.executed h n).mpr enough

theorem Safe.method {m} (ok : Safe p) (method : p.target = .method m) :
    p.call.receiver = some m.installed ∧
    Classes.Restricted.Entered m ⟨m.installed,if p.call.next then .next else .call⟩ := by
  rw [ok.receiver,ok.kind,method]
  refine ⟨rfl,?_⟩
  change Classes.Restricted.Entered m ⟨m.installed,if m.generator then .next else .call⟩
  cases gen : m.generator with
  | true => exact .resumed gen
  | false => exact .ordinary gen

structure Finished (p : Program) (h : Own) : Prop where
  checked : Verified p h
  called : p.callFrame = some
    ⟨if p.target.generator then .suspendedStart else .executing,p.initial⟩
  resumed : (p.callFrame >>= activate p.call.next) = some ⟨.executing,p.initial⟩
  committed : p.after h = ⟨.completed,p.final⟩
  bodyResult : p.launch h = some (p.after h,p.observation h,opened p.target.generator true)
  fifo : Runs (machine true) (opened p.target.generator true) (history p.target.generator true true)
    (p.done h)
  notified : (p.done h).reports = [Async.undef]
  store : (p.done h).tasks.lookup 0 = some (.settled (response p.target.generator true)) ∧
    (p.done h).tasks.lookup 1 = some (.settled Async.unitResult) ∧
    (p.done h).tasks.lookup 2 = some (.settled Async.unitResult)
  drained : (p.done h).tasks.queue = [] ∧ (p.done h).tasks.unhandled = []
  accepted : Async.Accepted .normal (p.done h).observed
  run : p.run h 2 = some (p.after h,p.observation h,p.done h)

theorem Verified.finished (v : Verified p h) : Finished p h := by
  have success := (v.safe.accepted_iff h).mpr v
  obtain ⟨body,cmp⟩ := (accepted p.target.generator (p.bodyOK h) (p.compared h)).mp success
  have ready := v.safe.launched h
  rw [body] at ready
  have completed : p.done h = closed p.target.generator true true := by
    rw [Program.done,body,cmp]
  have state := step_two p.target.generator true true
  rw [← completed] at state
  obtain ⟨_,empty,quiet,entry,first,second,reports⟩ := state
  exact ⟨v,v.safe.entry.1,v.safe.entry.2,by rw [Program.after,body,ite_eq_left rfl,v.count],
    ready,by rw [completed];exact reactions ..,reports,⟨entry,first,second⟩,⟨empty,quiet⟩,
    success,(v.safe.executed h 2).mpr (Nat.le_refl 2)⟩

def Program.Success (p : Program) (strict : Bool) : Prop :=
  Finished p .absent ∧ ∀ host, p.Allowed strict host → Finished p host

theorem Program.success (ok : p.check = true) (strict : Bool) : p.Success strict :=
  ⟨(verified ok (h := .absent) (strict := strict) (Own.standard _ _)).finished,
    fun _ allowed => (verified ok allowed).finished⟩

theorem robust (p : Program) : p.check = true ↔ p.Success false :=
  ⟨fun ok => Program.success ok false,
    fun all => (all.2 alternative (alternative_allowed _)).checked.detect⟩

theorem Safe.refuted (ok : Safe p) (bad : p.check = false) :
    let h := alternative
    p.Allowed false h ∧ p.run h 2 = some (p.after h,p.observation h,p.done h) ∧
    ¬ Async.Accepted .normal (p.done h).observed ∧
    ((p.done h).reports = [.testError 0,Async.undef] ∨ (p.done h).reports = [.testError 1]) ∧
    (p.done h).tasks.queue = [] ∧ (p.done h).tasks.unhandled = [] := by
  intro host
  have no : ¬ Async.Accepted .normal (p.done host).observed := by
    intro acceptedRun
    have yes := ((ok.accepted_iff host).mp acceptedRun).detect
    rw [bad] at yes
    cases yes
  have states := step_two p.target.generator (p.bodyOK host) (p.compared host)
  refine ⟨alternative_allowed _,(ok.executed host 2).mpr (Nat.le_refl 2),no,?_,
    states.2.1,states.2.2.1⟩
  rw [Program.done,states.2.2.2.2.2.2]
  cases body : p.bodyOK host with
  | false => exact .inl rfl
  | true =>
    cases cmp : p.compared host with
    | false => exact .inr rfl
    | true => exact False.elim (no ((accepted ..).mpr ⟨body,cmp⟩))

end JsProof.Test262.AsyncForbidden
