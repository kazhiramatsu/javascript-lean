import FlowClassForbiddenHost

/-!
A method starts immediately. A generator first returns a suspended
activation, leaving the host and counter alone, and then runs to
completion on next. Only next().value projects the implicit undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.RestrictedFlow
open Restricted
open Flow (Runs)

variable {s t : World} {m : Method} {p : Probe} {c : Call}

def final (s : World) (p : Probe) : World := {after s p with count := s.count + 1}

theorem increment_iff :
    Runs machine increment s () t ↔
      s.count < 9007199254740991 ∧ {s with count := s.count + 1} = t := by
  rw [increment,Runs.read_iff,require_bind,Runs.write_iff,Runs.done_iff,and_iff_right rfl]

theorem body_iff :
    Runs machine (runBody m p) s () t ↔
      p.Passed m s.host ∧ s.count < 9007199254740991 ∧ final s p = t := by
  have same : (after s p).count = s.count := by cases p <;> rfl
  rw [runBody,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,body,inc⟩
    obtain ⟨ok,rfl⟩ := test_iff.mp body
    rw [increment_iff,same] at inc
    exact ⟨ok,inc⟩
  · rintro ⟨ok,inc⟩
    refine ⟨(),_,test_iff.mpr ⟨ok,rfl⟩,?_⟩
    rw [increment_iff,same]
    exact inc

inductive Seen where
  | ignored
  | value (d : Values.Datum)

def projection : Suffix → Seen
  | .nextValue => .value .undef
  | _ => .ignored

def finish (how : Suffix) : Result → Task Seen
  | .completed d => .done (if how = .nextValue then .value d else .ignored)
  | _ => .blocked "expected a generator result"

def continuation (how : Suffix) : Result → Task Seen
  | .returned =>
    if how = .call then .done .ignored else .blocked "expected a generator"
  | .suspended m p =>
    if how = .call then .blocked "method body not entered"
    else .request (.resume m p) (finish how)
  | _ => .blocked "unexpected method result"

def invoke (m : Method) (p : Probe) (c : Call) : Task Seen :=
  (require (c.receiver = m.installed)).bind fun _ => .request (.call m p) (continuation c.action)

theorem suspended (gen : m.generator = true) :
    Runs machine (.send (.call m p)) s (.suspended m p) s := by
  rw [Runs.send_iff]
  refine ⟨trivial,?_⟩
  change Runs machine (expand (.call m p)) s (.suspended m p) s
  rw [expand,ite_eq_left gen]
  exact .done

variable {seen : Seen} {how : Suffix}

theorem next_iff (gen : m.generator = true) (resumed : how ≠ .call) :
    Runs machine (continuation how (.suspended m p)) s seen t ↔
      Runs machine (runBody m p) s () t ∧ projection how = seen := by
  rw [continuation,ite_eq_right resumed,request,expand,ite_eq_left gen]
  have project : (if how = .nextValue then Seen.value .undef else .ignored) = projection how := by
    cases how <;> rfl
  constructor
  · rintro ⟨_,_,run,last⟩
    obtain ⟨body,rfl⟩ := after_check.mp run
    rw [finish,project,Runs.done_iff] at last
    obtain ⟨rfl,rfl⟩ := last
    exact ⟨body,rfl⟩
  · rintro ⟨body,rfl⟩
    exact ⟨_,_,after_check.mpr ⟨body,rfl⟩,Runs.done_iff.mpr ⟨project,rfl⟩⟩

theorem invoke_iff :
    Runs machine (invoke m p c) s seen t ↔
      Entered m c ∧ Runs machine (runBody m p) s () t ∧ projection c.action = seen := by
  obtain ⟨receiver,how⟩ := c
  rw [invoke,require_bind]
  dsimp only
  constructor
  · rintro ⟨rfl,rest⟩
    obtain ⟨_,_,run,last⟩ := request.mp rest
    rw [expand] at run
    cases gen : m.generator with
    | false =>
      rw [gen,ite_eq_right (by decide)] at run
      obtain ⟨body,rfl⟩ := after_check.mp run
      cases how <;> cases last
      exact ⟨.ordinary gen,body,rfl⟩
    | true =>
      rw [ite_eq_left gen] at run
      cases run
      cases how with
      | call => cases last
      | next => exact ⟨.resumed gen,(next_iff gen (by decide)).mp last⟩
      | nextValue => exact ⟨.projected gen,(next_iff gen (by decide)).mp last⟩
  · rintro ⟨entered,body,rfl⟩
    cases entered with
    | ordinary gen =>
      refine ⟨rfl,request.mpr ⟨.returned,t,?_,.done⟩⟩
      rw [expand,gen,ite_eq_right (by decide)]
      exact after_check.mpr ⟨body,rfl⟩
    | resumed gen | projected gen =>
      exact ⟨rfl,request.mpr ⟨.suspended m p,s,
        (Runs.send_iff.mp (suspended gen)).2,(next_iff gen (by decide)).mpr ⟨body,rfl⟩⟩⟩

end JsProof.Test262.Classes.RestrictedFlow
