import JModelProxyInspectActions

/-! The command execution and the profile transition agree at each
store boundary. Expose all three classes of descriptor operations in
a form that can be bound to the current program position. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.InspectTarget
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Properties (Fields)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements insist fetch)
open Flow.Linear.Commands (receipt exact_run)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num key)
open Test262.ProxyForward (inert trapId targetId handlerId otherId links)
open Test262.ProxyUpdate (Memory)
open Test262.ProxyInspect (Section Model Action Expect Probe ops access Support)
open ProxyTransit (V Code named successes)
open ProxyCommit (Methods Models Stage stage Command expect EndpointAt)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {k : Key} {a : Action}
  {m : Model} {id : ObjectId} {want : Expect} {xs ys : List Action}

theorem step_iff :
    Runs machine (action s a) h () t ↔ Test262.ProxyInspect.Step s h a t := by
  cases a with
  | define => exact defined_iff
  | observe => exact observation
  | verify => exact verification
  | read k v => exact exact_run (equals s.model targetId k v h)
  | equalTo p k v => exact exact_run (equals s.model (s.holder p) k v h)
  | notWritable k => exact exact_run (negative_eq s.model k h)
  | array vs =>
    exact exact_run (seq_eq (equals s.model targetId Objects.Assign.lengthKey (num vs.length) h)
      (elements_eq s.model 0 vs))
  | calls n =>
    dsimp only [Test262.ProxyInspect.Step,Test262.ProxyInspect.next,action]
    rw [ProxyCommit.demanded,decide_eq_true_iff]
    by_cases yes : h.extra.calls = n
    · rw [ite_eq_left yes,and_iff_right yes,Option.some.injEq]
    · rw [ite_eq_right yes]
      exact ⟨fun bad => (yes bad.1).elim,fun bad => (by cases bad)⟩
  | prevent =>
    dsimp only [Test262.ProxyInspect.Step,Test262.ProxyInspect.next,action]
    rw [ProxyCommit.bool,atomic]
    cases Objects.Integrity.ordinary.prevent h targetId with
    | none => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
    | some pair =>
      obtain ⟨c,u⟩ := pair
      cases c with
      | typeError | throwValue => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
      | normal b => cases b <;> exact ⟨fun eq => (by cases eq <;> rfl),fun eq => (by cases eq <;> rfl)⟩

theorem started :
    Test262.ProxyInspect.Trace s h xs ↔ ∃ t, Walk (action s) h xs t := by
  refine ProxyCommit.program (edge := Test262.ProxyInspect.Step s) (fun _ => .done) ?_ step_iff
  intro h a tail
  constructor
  · intro tr; cases tr with | more first last => exact ⟨_,first,last⟩
  · exact fun ⟨_,first,last⟩ => .more first last

def Witness (s : Section) (h : Heap Memory) (a : Action) (t : Heap Memory) : Prop :=
  match a with
  | .define p k d want =>
    let api := ops s.model
    EndpointAt api.links (api.select .define) methods.define
      (fun i => lift (fun u => api.direct u i k d)) (ProxyCommit.edit api k d)
      3 (s.holder p) h want.status t
  | .observe k =>
    ∃ d, EndpointAt links ((ops s.model).select .own) methods.own
      (fun i => lift (fun u => Objects.Integrity.ordinary.own u i k))
      (ProxyCommit.report (ops s.model) k) 3 s.exposed h d t
  | .verify p k probe => Phase s.model (s.holder p) k probe h t
  | _ => Runs machine (action s a) h () t

theorem witness :
    Runs machine (action s a) h () t ↔ Witness s h a t := by
  unfold Witness
  cases a with
  | define p k d want =>
    exact ProxyCommit.bool.trans (ProxyCommit.endpoint (models s.model).define).symm
  | observe =>
    rw [action,Runs.bind_iff]
    constructor
    · rintro ⟨d,u,hit,done⟩
      cases done
      exact ⟨d,(ProxyCommit.endpoint (models s.model).own).mpr (ProxyTransit.succeeded.mp hit)⟩
    · exact fun ⟨d,hit⟩ => ⟨d,t,
        ProxyTransit.succeeded.mpr ((ProxyCommit.endpoint (models s.model).own).mp hit),.done⟩
  | verify => exact phase
  | _ => rfl

end JsProof.JSCert.Registered.InspectTarget
