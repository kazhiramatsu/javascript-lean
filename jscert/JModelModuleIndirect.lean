import JModelModuleIndirectRead
import JModelModuleIndirectSteps

/-!
Use the default export as the identity checked in the callback. In the
projected linked state it is precisely import number one. The final
notice distinguishes successful scalar comparison from a handled
assertion failure independently of the loader timing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IndirectFile
open Test262 Test262.DynamicIndirect
open Flow (Runs System)
open Flow.Linear (machine)
open Modules (File)
variable {W Q R : Type} {sys : System W Q R} {s : W} {strict : Bool}
  {root middle leaf : File} {q : Trial} {time : Timing} {r : Report}

def Client (q : Trial) (time : Timing) (r : Report) :=
  ∃ id, Runs machine (IndirectCell.readDefault q.first) q.state (.promise id) q.state ∧
    Runs machine (IndirectSteps.jobs time id q.passed) {} r r.state

theorem client_iff : Client q time r ↔ client q time = some r := by
  rw [Client,client]
  constructor
  · rintro ⟨id,read,ran⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,(IndirectCell.read_iff.mp read).1,
      IndirectSteps.jobs_iff.mp ran⟩
  · intro h
    obtain ⟨value,read,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases value with
    | regular => cases h
    | promise id =>
      exact ⟨id,IndirectCell.read_iff.mpr ⟨read,rfl⟩,IndirectSteps.jobs_iff.mpr h⟩

theorem traced (g : Graph strict root middle leaf q) (h : Client q time r) :
    Trace time q.passed r := by
  obtain ⟨id,read,jobs⟩ := h
  have eq := Option.some.inj ((IndirectCell.read_iff.mp read).1.symm.trans g.issued.exported)
  cases eq
  exact IndirectSteps.traced jobs

theorem passed_iff (g : Graph strict root middle leaf q) :
    q.passed = true ↔ NamespaceRead.Scalar q.second "default" q.caller.expected := by
  obtain ⟨actual,found,comparison⟩ := g.actual_value
  rw [comparison,NamespaceRead.scalar_iff,found]
  exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

theorem notice (g : Graph strict root middle leaf q) (h : Client q time r) :
    r.state.queue = [] ∧ r.state.unhandled = [] ∧
    (r.notices = [[.scalar .undef]] ↔ NamespaceRead.Scalar q.second "default" q.caller.expected) := by
  have complete := (traced g h).last
  refine ⟨complete.idle,complete.handled,?_⟩
  rw [complete.observed,← passed_iff g]
  cases q.passed
  · exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

def Evidence (sys : System W Q R) (s : W) (strict : Bool) (root middle leaf : File) (q : Trial) :=
  IndirectRead.Sources sys s strict root middle leaf q ∧
    ∀ time, ∃ r, Client q time r ∧ r.notices = [[.scalar .undef]]

theorem evidence_iff : Evidence sys s strict root middle leaf q ↔
    Completed strict root middle leaf q := by
  rw [Evidence,IndirectRead.sources_iff]
  constructor
  · rintro ⟨g,all⟩
    obtain ⟨r,ran,seen⟩ := all .beforeAdoption
    have live := (notice g ran).2.2.mp seen
    refine ⟨g,NamespaceRead.scalar_iff.mp live,?_⟩
    intro t
    obtain ⟨out,h,ok⟩ := all t
    have trace := traced g h
    rw [(passed_iff g).mpr ((notice g h).2.2.mp ok)] at trace
    exact ⟨out,client_iff.mp h,trace⟩
  · intro h
    refine ⟨h.resolved,?_⟩
    intro t
    obtain ⟨r,run,trace⟩ := h.callbacks t
    exact ⟨r,client_iff.mpr run,trace.last.observed⟩

def Observation (sys : System W Q R) (s : W) (strict : Bool) (files : List File) : Prop :=
  ∃ root middle leaf q, files = [root,middle,leaf] ∧
      Evidence sys s strict root middle leaf q

theorem file (sys : System W Q R) (s : W) (strict : Bool) (files : List File) :
    DynamicIndirect.Pass strict files ↔
    Observation sys s strict files := by
  unfold Observation
  constructor
  · rintro ⟨root,middle,leaf,q,eq,h⟩; exact ⟨_,_,_,_,eq,evidence_iff.mpr h⟩
  · rintro ⟨root,middle,leaf,q,eq,h⟩; exact ⟨_,_,_,_,eq,evidence_iff.mp h⟩

end JsProof.JSCert.Registered.IndirectFile
