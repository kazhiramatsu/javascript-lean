import FlowAsyncForbiddenEntry

/-!
Test each observable predicate in evaluation order. The numeric comparison
can fail before the identity check. Descriptor changes precede both tests
and survive a failure, while only a successful body updates the counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncForbiddenComposition
open Classes
open Classes.Restricted (Probe Own)
open AsyncForbidden (Job World Observation Check Frame Phase Safe)
open Flow (Runs)

def inspect (p : AsyncForbidden.Program) : Code Observation :=
  match p.probe with
  | .direct key expected =>
      .done (.direct key (AsyncForbidden.own p.target.generator p.target.display key) expected)
  | .indirect b =>
      (host.lift id (RestrictedFlow.query b)).bind fun r => .done (.indirect r b.expected)

def tests : List Check → Code Bool
  | [] => .done true
  | c::cs => .read fun _ => if c.passed then tests cs else .done false

def commit (ok : Bool) : Code Unit :=
  let inc := if ok then host.lift id RestrictedFlow.increment else .done ()
  inc.bind fun _ => .read fun s => .write {s with phase := some .completed} (.done ())

def body (p : AsyncForbidden.Program) : Code (Observation × Bool) :=
  (inspect p).bind fun obs =>
    (tests obs.events).bind fun ok =>
      (commit ok).bind fun _ => .done (obs,ok)

variable {p : AsyncForbidden.Program} {s t : State} {ok : Bool}

theorem inspect_iff {o : Observation} :
    Runs machine (inspect p) s o t ↔
      o = p.observation s.helper.host ∧
      t = {s with helper := RestrictedFlow.after s.helper p.probe} := by
  rw [inspect,AsyncForbidden.Program.observation]
  cases p.probe with
  | direct =>
    rw [Runs.done_iff]
    exact ⟨fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩,fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩
  | indirect b =>
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,ask,done⟩
      obtain ⟨rfl,rfl⟩ := query_iff.mp ask
      cases done
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,_,query_iff.mpr ⟨rfl,rfl⟩,.done⟩

theorem all_tests (cs : List Check) (s : State) : Runs machine (tests cs) s (cs.all Check.passed) s := by
  induction cs with
  | nil => exact .done
  | cons c cs ih =>
    rw [tests,Runs.read_iff,List.all_cons]
    cases c.passed with
    | true => exact ih
    | false => exact .done

theorem tests_iff {cs : List Check} :
    Runs machine (tests cs) s ok t ↔ ok = cs.all Check.passed ∧ t = s := by
  constructor
  · exact fun run => run.deterministic (all_tests _ _)
  · rintro ⟨rfl,rfl⟩; exact all_tests _ _

theorem observation (o : Observation) : o.events.all Check.passed = o.ok := by
  cases o with
  | direct =>
    rw [Observation.events,List.all_cons,List.all_nil,Bool.and_true]
    rfl
  | indirect r n =>
    rw [Observation.events,List.all_append,Observation.ok]
    cases r.compare <;> cases r.distinguish <;>
      simp only [Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,
        ite_true,Bool.false_eq_true,ite_false,List.all_cons,List.all_nil,Bool.and_true,Check.passed]

theorem commit_iff :
    Runs machine (commit ok) s () t ↔
      (ok = true → s.helper.count < 9007199254740991) ∧
      t = {s with
        phase := some .completed
        helper := {s.helper with count := if ok then s.helper.count + 1 else s.helper.count}} := by
  rw [commit,Runs.bind_iff]
  cases ok with
  | false =>
    constructor
    · rintro ⟨_,_,first,last⟩
      cases first
      cases Runs.write_iff.mp (Runs.read_iff.mp last)
      exact ⟨fun bad => (by cases bad),rfl⟩
    · rintro ⟨_,rfl⟩; exact ⟨_,_,.done,.read (.write .done)⟩
  | true =>
    constructor
    · rintro ⟨_,_,first,last⟩
      obtain ⟨⟨⟩,_,inc,rfl,rfl⟩ := (host_fits.iff id).mp first
      obtain ⟨small,rfl⟩ := RestrictedFlow.increment_iff.mp inc
      cases Runs.write_iff.mp (Runs.read_iff.mp last)
      exact ⟨fun _ => small,rfl⟩
    · rintro ⟨small,rfl⟩
      exact ⟨_,_,host_fits.forward id (RestrictedFlow.increment_iff.mpr ⟨small rfl,rfl⟩) rfl,
        .read (.write .done)⟩

def revised (p : AsyncForbidden.Program) (h : Own) :=
  RestrictedFlow.after ⟨h,p.initial⟩ p.probe

def committed (p : AsyncForbidden.Program) (h : Own) : State :=
  ⟨{revised p h with count := (p.after h).count},some .completed,⟨{},[]⟩⟩

theorem after_count (p : AsyncForbidden.Program) (h : Own) :
    (revised p h).count = p.initial := by
  rw [revised]; cases p.probe <;> rfl

theorem body_run (ready : Safe p) (h : Own) :
    Runs machine (body p) (active p h) (p.observation h,p.bodyOK h) (committed p h) := by
  let obs := p.observation h
  let m := {active p h with helper := revised p h}
  have observed : Runs machine (inspect p) (active p h) obs m := inspect_iff.mpr ⟨rfl,rfl⟩
  have count : m.helper.count = p.initial := after_count p h
  have checked : Runs machine (tests obs.events) m (p.bodyOK h) m :=
    tests_iff.mpr ⟨(observation obs).symm,rfl⟩
  have stored : Runs machine (commit (p.bodyOK h)) m () (committed p h) := by
    rw [commit_iff,count]
    exact ⟨fun _ => ready.bound,rfl⟩
  exact Runs.bind_iff.mpr ⟨_,_,observed,Runs.bind_iff.mpr ⟨_,_,checked,
    Runs.bind_iff.mpr ⟨_,_,stored,.done⟩⟩⟩

theorem body_iff {h : Own} {out : Observation × Bool} (ready : Safe p) :
    Runs machine (body p) (active p h) out t ↔
    out = (p.observation h,p.bodyOK h) ∧ t = committed p h := by
  constructor
  · exact fun run => run.deterministic (body_run ready h)
  · rintro ⟨rfl,rfl⟩; exact body_run ready h

theorem failed_keeps_change {h : Own} {b : Restricted.Indirect} {o : Observation}
    (ready : Safe p) (kind : p.probe = .indirect b)
    (failed : Runs machine (body p) (active p h) (o,false) t) :
    t.helper.host = b.updated h ∧ t.helper.count = p.initial ∧ t.phase = some .completed := by
  obtain ⟨same,rfl⟩ := (body_iff ready).mp failed
  have no := (Prod.mk.inj same).2.symm
  rw [committed,revised,kind,AsyncForbidden.Program.after,no]
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncForbiddenComposition
