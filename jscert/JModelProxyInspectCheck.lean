import JModelProxyInspectWritable
import JModelProxyInspectEnumerable

/-! Configuration probes inspect the actual descriptor after deletion.
Missing fields skip the corresponding effect, while omitted data values
avoid the subsequent [[Get]]. -/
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

def configurable (m : Model) (id : ObjectId) (k : Key) : Plan Bool :=
  (successes (ProxyCommit.remove (ops m) methods 3 k id)).bind fun _ =>
    (own m id k).bind fun d => .done d.isNone

theorem config_eq (m id k h) :
    effect (configurable m id k) h = Test262.ProxyInspect.configurable m id k h := by
  rw [configurable,sequence,successes,sequence,
    effect_of_implements (ProxyCommit.remove_iff (models m) 3 k id)]
  unfold Test262.ProxyInspect.configurable
  cases Objects.Proxies.Forward.Mutations.remove (ops m) 3 k h id with
  | none => rfl
  | some pair =>
    obtain ⟨status,u⟩ := pair
    cases status with
    | typeError | throwValue => rfl
    | normal b =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
      rw [sequence,own_eq]
      rfl

theorem configured {b : Bool} :
    Runs machine (configurable m id k) h b t ↔
      ∃ a u d, Stage (ProxyCommit.remove (ops m) methods 3 k id) h a u ∧
        Runs machine (own m id k) u d t ∧ d.isNone = b := by
  rw [configurable,Runs.bind_iff]
  constructor
  · rintro ⟨a,u,del,rest⟩
    obtain ⟨d,_,seen,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨a,u,d,stage.mpr (ProxyTransit.succeeded.mp del),seen,rfl⟩
  · rintro ⟨a,u,d,del,seen,rfl⟩
    exact ⟨a,u,ProxyTransit.succeeded.mpr (stage.mp del),Runs.bind_iff.mpr ⟨d,t,seen,.done⟩⟩

def equalTo (m : Model) (id : ObjectId) (k : Key) (v : V) : Command Memory :=
  (read m id k).bind fun actual => insist (Test262.Properties.same actual v) (.done ())

theorem equals (m id k v h) :
    effect (equalTo m id k v) h = (Test262.ProxyInspect.equalTo m h id k v).map receipt := by
  rw [equalTo,sequence,read_eq]
  unfold Test262.ProxyInspect.equalTo
  cases Test262.ProxyInspect.read m h id k with
  | none => rfl
  | some pair =>
    obtain ⟨actual,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases Test262.Properties.same actual v <;> rfl

def valueCheck (m : Model) (id : ObjectId) (k : Key) (d : Descriptor) : Option V → Command Memory
  | none => .done ()
  | some v =>
    let old := match d with | .data x .. => x | _ => Objects.Value.undef
    insist (Test262.Properties.same old v) (equalTo m id k v)

theorem value_eq (m id k d v h) :
    effect (valueCheck m id k d v) h =
      (Test262.ProxyInspect.valueCheck m h id k d v).map receipt := by
  cases v with
  | none => rfl
  | some v =>
    cases d with
    | data old w e c =>
      dsimp only [valueCheck,Test262.ProxyInspect.valueCheck]
      cases Test262.Properties.same old v
      · rfl
      · exact equals _ _ _ _ _
    | accessor =>
      dsimp only [valueCheck,Test262.ProxyInspect.valueCheck]
      cases Test262.Properties.same .undef v
      · rfl
      · exact equals _ _ _ _ _

end JsProof.JSCert.Registered.InspectTarget
