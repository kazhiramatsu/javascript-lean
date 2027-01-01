import FlowClassForbiddenPlan
import FlowRun

/-!
The descriptor guard uses the original attributes. The subsequent
function call and possible getter read use the updated descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.RestrictedFlow
open Restricted
open Flow (Runs)

variable {s t : World} {b : Indirect} {answer : Result} {r : Restricted.Execution}

theorem helper :
    Runs machine readHelper s answer t ↔ answer = .property s.host.query ∧ s = t := by
  have run : Runs machine readHelper s (.property s.host.query) s := by
    rw [readHelper,Runs.read_iff]
    cases s.host with
    | absent => exact .done
    | present kind _ _ =>
      cases kind with
      | data => exact .done
      | accessor => exact .request trivial .done .done
  constructor
  · exact fun actual =>
      ⟨(actual.deterministic run).1,(run.deterministic actual).2⟩
  · rintro ⟨rfl,rfl⟩; exact run

def revision (b : Indirect) (s : World) : World := {s with host := b.updated s.host}

theorem update (b : Indirect) (s : World) :
    Runs machine (if s.host.configurable && b.enabled then change b.change else .done ())
      s () (revision b s) := by
  rw [revision,Indirect.updated]
  split
  · exact .read (.write .done)
  · exact .done

theorem query_exact :
    Runs machine (query b) s r t ↔ r = b.execute s.host ∧ t = revision b s := by
  have run : Runs machine (query b) s (b.execute s.host) (revision b s) := by
    rw [query,Runs.read_iff]
    refine Runs.bind_iff.mpr ⟨(),_,update b s,request.mpr
      ⟨.property (revision b s).host.query,revision b s,?_,?_⟩⟩
    · exact helper.mpr ⟨rfl,rfl⟩
    · exact .read .done
  constructor
  · exact fun actual => actual.deterministic run
  · rintro ⟨rfl,rfl⟩; exact run

theorem preserves (run : Runs machine (query b) s r t) :
    t.host.configurable = s.host.configurable ∧ r.before = s.host ∧
    r.after = t.host ∧ r.value = t.host.query ∧ t.count = s.count := by
  obtain ⟨rfl,rfl⟩ := query_exact.mp run
  exact ⟨b.preserves s.host,rfl,rfl,rfl,rfl⟩

private theorem guarded {p : Prop} [Decidable p] (condition : Bool) :
    Runs machine (if condition then require p else .done ()) s () t ↔
      (condition = true → p) ∧ s = t := by
  cases condition with
  | false =>
    rw [ite_eq_right (by decide),Runs.done_iff]
    exact ⟨fun ok => ⟨fun e => (by cases e),ok.2⟩,fun ok => ⟨rfl,ok.2⟩⟩
  | true =>
    rw [ite_eq_left rfl,requires]
    exact ⟨fun ok => ⟨fun _ => ok.1,ok.2⟩,fun ok => ⟨ok.1 rfl,ok.2⟩⟩

theorem compare_iff {n : Nat} :
    Runs machine (compare n r) s () t ↔ r.Passed n ∧ s = t := by
  rw [compare,Runs.bind_iff,Restricted.Execution.Passed]
  constructor
  · rintro ⟨⟨⟩,_,first,last⟩
    obtain ⟨num,rfl⟩ := (guarded _).mp first
    obtain ⟨id,rfl⟩ := (guarded _).mp last
    exact ⟨⟨num,id⟩,rfl⟩
  · rintro ⟨⟨num,id⟩,rfl⟩
    exact ⟨(),_,(guarded _).mpr ⟨num,rfl⟩,(guarded _).mpr ⟨id,rfl⟩⟩

def after (s : World) : Probe → World
  | .direct .. => s
  | .indirect step => revision step s

theorem test_iff {m : Method} {p : Probe} :
    Runs machine (test m p) s () t ↔ p.Passed m s.host ∧ after s p = t := by
  cases p with
  | direct key expected => exact Runs.read_iff.trans requires
  | indirect x =>
    rw [test,Runs.bind_iff,after,Probe.Passed]
    constructor
    · rintro ⟨_,_,observed,verified⟩
      obtain ⟨rfl,rfl⟩ := query_exact.mp observed
      exact compare_iff.mp verified
    · exact fun ok => ⟨_,_,query_exact.mpr ⟨rfl,rfl⟩,compare_iff.mpr ok⟩

end JsProof.Test262.Classes.RestrictedFlow
