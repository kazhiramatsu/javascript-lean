import JModelProxyInspectProperty

/-! Decompose a successful helper call into exact store cuts.
Only the present-pair branch performs the second own lookup. -/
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

def Checks (m : Model) (id : ObjectId) (k : Key) (d : Descriptor)
    (fs : Fields) (u t : Heap Memory) : Prop :=
  ∃ other a b c e,
    Runs machine (own m id k) u (some other) a ∧
    Runs machine (valueCheck m id k d fs.value) a () b ∧
    Runs machine (enumerated m id k d fs.enumerable) b () c ∧
    Runs machine (written m id k d fs.writable) c () e ∧
    Runs machine (removed m id k d fs.configurable) e () t

def Phase (m : Model) (id : ObjectId) (k : Key) (probe : Probe) (h t : Heap Memory) : Prop :=
  ∃ original u, Runs machine (own m id k) h original u ∧
    match original,probe.expected m h with
    | none,none => u = t
    | some d,some fs => Checks m id k d fs u t
    | _,_ => False

theorem field_steps {d fs} :
    Runs machine (fields m id k d fs) h () t ↔
    ∃ b c e,
      Runs machine (valueCheck m id k d fs.value) h () b ∧
      Runs machine (enumerated m id k d fs.enumerable) b () c ∧
      Runs machine (written m id k d fs.writable) c () e ∧
      Runs machine (removed m id k d fs.configurable) e () t := by
  constructor
  · intro run
    obtain ⟨_,b,val,tail⟩ := Runs.bind_iff.mp run
    obtain ⟨_,c,enum,tail⟩ := Runs.bind_iff.mp tail
    obtain ⟨_,e,write,last⟩ := Runs.bind_iff.mp tail
    exact ⟨_,_,_,val,enum,write,last⟩
  · rintro ⟨b,c,e,val,enum,write,last⟩
    exact Runs.bind_iff.mpr ⟨(),_,val,Runs.bind_iff.mpr
      ⟨(),_,enum,Runs.bind_iff.mpr ⟨(),_,write,last⟩⟩⟩

theorem phase {probe} :
    Runs machine (verify m id k probe) h () t ↔ Phase m id k probe h t := by
  rw [verify,Runs.read_iff,Runs.bind_iff,Phase]
  refine exists_congr fun original => exists_congr fun u => and_congr_right fun _ => ?_
  cases original <;> cases probe.expected m h
  · exact ⟨fun hit => (Runs.done_iff.mp hit).2,fun eq => Runs.done_iff.mpr ⟨rfl,eq⟩⟩
  · exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  · exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  · constructor
    · intro run
      obtain ⟨d,a,again,tail⟩ := Runs.bind_iff.mp run
      cases d with
      | none => cases tail
      | some d =>
        obtain ⟨b,c,e,phases⟩ := field_steps.mp tail
        exact ⟨d,a,b,c,e,again,phases⟩
    · rintro ⟨d,a,b,c,e,again,phases⟩
      exact Runs.bind_iff.mpr ⟨_,_,again,field_steps.mpr ⟨b,c,e,phases⟩⟩

end JsProof.JSCert.Registered.InspectTarget
