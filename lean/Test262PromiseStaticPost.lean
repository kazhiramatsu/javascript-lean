import Test262PromiseStaticExec

/-!
Postconditions tie source observations to the same capability, constructor and task store after every assertion. Rejection diagnostics identify the exact outstanding promise and require its actual rejected entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseStatic
open PromiseTry (State Recorded)
open AsyncPromiseTry (initial)

theorem preserved {s t : State} {xs : List Bool} (ok : Recorded s xs t) :
    t.world.nextPair = s.world.nextPair ∧ t.world.trace = s.world.trace ∧
    t.world.claimed = s.world.claimed := by
  induction ok with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons _ ih => exact ih

def Owner.count : Owner → Nat
  | .counted => 1
  | _ => 0

def Owner.saved : Owner → Option PromiseTry.Executor
  | .counted => some ⟨initial.fresh⟩
  | _ => none

theorem Owner.bounded (k : Owner) : k.count ≤ 2^53 := by cases k <;> decide

theorem Invoked.saved {q : Request} {b : Reply} (ok : Invoked {} q b) :
    b.state.count = q.owner.count ∧ b.state.saved = q.owner.saved := by
  obtain ⟨t,w,rfl,_,rfl⟩ := ok
  cases q with
  | mk op k v => cases k <;> cases op <;> exact ⟨rfl,rfl⟩

def Observations (c : Check) (s : State) : Prop :=
  let q := c.request
  ∃ b, Properties b c ∧ b.family = q.owner.family ∧ b.promise = 0 ∧
    b.members = q.method.record (q.method.before {}).world.nextObject initial.fresh ∧
    Changed initial.tasks (q.answer {}) s.world.tasks ∧
    s.trace = q.owner.events (q.method.before {}) ++ [.returned 0] ∧
    s.count = q.owner.count ∧ s.saved = q.owner.saved ∧
    b.state.count = s.count ∧ b.state.saved = s.saved ∧
    b.state.world.tasks = s.world.tasks ∧ b.state.world.claimed = s.world.claimed

theorem after_success {c : Check} {b : Reply} {s : State}
    (ok : c.valid = true) (called : Invoked {} c.request b)
    (done : Recorded b.state (c.tests b) s) : Observations c s := by
  obtain ⟨family,promise,members,log⟩ := called.creation
  obtain ⟨count,saved⟩ := called.saved
  obtain ⟨tasks,trace,capture,n⟩ := done.retains
  have properties := c.properties b s ok (by rw [count]; exact Owner.bounded _) done
  refine ⟨b,properties,family,promise,members,?_,trace.trans log,n.trans count,
    capture.trans saved,n.symm,capture.symm,tasks.symm,(preserved done).2.2.symm⟩
  rw [tasks]
  exact called.changed ⟨rfl,rfl⟩

def Facts (s : State) : File → Prop
  | .prefixChecks h ps =>
    (∀ head, h = some head → functionTag = head.expected) ∧
    (∀ p ∈ ps, p.probe.receiver.kind = p.probe.expected) ∧
    s.world.tasks = initial.tasks ∧ s.world.nextPair = 0 ∧ s.world.trace = [] ∧
    s.saved = none ∧ s.count = 0
  | .positive c => Observations c s

theorem File.Execution.facts {f : File} {s : State} (run : f.Execution s) : Facts s f := by
  cases run with
  | positive ok called done => exact after_success ok called done
  | @prefixChecks h ps _ e =>
    obtain ⟨t,ok,run⟩ := e
    obtain ⟨tasks,pair,native,saved,count⟩ := run.untouched
    obtain ⟨tasks₀,_,saved₀,count₀⟩ := ok.retains
    obtain ⟨pair₀,native₀,_⟩ := preserved ok
    refine ⟨?_,run.expected,tasks.trans tasks₀,pair.trans pair₀,native.trans native₀,
      saved.trans saved₀,count.trans count₀⟩
    intro head eq
    cases eq
    exact (prior_iff head).mp ok.accepted

def File.Post (f : File) (last : State) : Prop := Facts last f ∧ last.Normal

theorem File.Success.post {f : File} {last : State} (ok : f.Success last) : f.Post last :=
  ⟨ok.1.facts,ok.2⟩

def Method.warns : Method → Bool
  | .group .any | .reject => true
  | _ => false

theorem Request.warning (q : Request) :
    rejected (q.answer {}) = q.method.warns := by
  cases q with
  | mk op k v =>
    cases op with
    | group which => cases which <;> rfl
    | _ => rfl

def File.warns : File → Bool
  | .positive c => c.request.method.warns
  | .prefixChecks _ _ => false

theorem File.Execution.unhandled {f : File} {s : State} (ok : f.Execution s) :
    s.world.tasks.unhandled = if f.warns then [0] else [] := by
  have facts := ok.facts
  cases f with
  | prefixChecks =>
    rw [facts.2.2.1]
    rfl
  | positive c =>
    obtain ⟨_,_,_,_,_,changed,_⟩ := facts
    rw [changed.unhandled,Request.warning]
    rfl

theorem File.diagnostic_reason {f : File} (tracked : f.diagnostic = true) :
    f.warns = true ∧ ∃ s reason, f.Execution s ∧ Notification s ∧
      s.world.tasks.lookup 0 = some (.settled (.rejected reason)) := by
  obtain ⟨s,run,notice⟩ := f.diagnostic_iff.mp tracked
  have eq := run.unhandled
  rw [notice.unhandled] at eq
  have warns : f.warns = true := by
    cases test : f.warns with
    | true => rfl
    | false => rw [test] at eq; cases eq
  refine ⟨warns,s,?_⟩
  have facts := run.facts
  cases f with
  | prefixChecks => cases warns
  | positive c =>
    obtain ⟨_,_,_,_,_,changed,_⟩ := facts
    have e := changed.latest
    have h := (Request.warning c.request).trans warns
    cases a : c.request.answer {} with
    | none => rw [a] at h; cases h
    | some x =>
      cases x with
      | fulfilled => rw [a] at h; cases h
      | rejected reason =>
        rw [a] at e
        exact ⟨reason,run,notice,e⟩

end JsProof.Test262.PromiseStatic
