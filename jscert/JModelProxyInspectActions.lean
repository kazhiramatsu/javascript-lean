import JModelProxyInspectPhases

/-! The top-level instructions dispatch to the same operations as the
helper probes. Array comparison reads length before indexed elements. -/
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
open Objects.Assign (lengthKey indexKey)
open Test262.ProxyInspect (defined)

def define (s : Section) (proxy : Bool) (k : Key) (d : Fields)
    (want : Expect) : Command Memory :=
  expect (ProxyCommit.define (ops s.model) methods 3 k d (s.holder proxy))
    (fun b => decide (b = want.status))

theorem defined_iff {p d} :
    Runs machine (define s p k d want) h () t ↔ defined s h p k d want t := by
  rw [define,ProxyCommit.bool,ProxyCommit.define_iff (models s.model)]
  dsimp only
  rw [Objects.Proxies.Forward.Mutations.defined_iff]
  unfold defined
  exact ⟨fun done => ⟨done,by cases want <;> rfl⟩,fun done => done.1⟩

def elements (m : Model) (i : Nat) : List V → Command Memory
  | [] => .done ()
  | v::rest => seq (equalTo m targetId (indexKey i) v) (elements m (i+1) rest)

theorem elements_eq (m i vs h) :
    effect (elements m i vs) h = (Test262.ProxyInspect.elements m h i vs).map receipt := by
  induction vs generalizing i h with
  | nil => rfl
  | cons v vs ih =>
    rw [elements,Test262.ProxyInspect.elements]
    exact seq_eq (equals m targetId (indexKey i) v h) (ih (i+1))

def action (s : Section) : Action → Command Memory
  | .define p k d want => define s p k d want
  | .observe k => (own s.model s.exposed k).bind (fun _ => .done ())
  | .verify p k probe => verify s.model (s.holder p) k probe
  | .read k v => equalTo s.model targetId k v
  | .equalTo p k v => equalTo s.model (s.holder p) k v
  | .notWritable k => notWritable s.model k
  | .array vs => seq (equalTo s.model targetId lengthKey (num vs.length))
      (elements s.model 0 vs)
  | .calls n => ProxyCommit.demand (fun h => decide (h.extra.calls = n))
  | .prevent => expect (lift (fun h => Objects.Integrity.ordinary.prevent h targetId))
      (fun b => decide (b = true))

theorem observation :
    Runs machine (action s (.observe k)) h () t ↔
      ∃ d, Objects.Proxies.Forward.Mutations.Reported (ops s.model) 3 k h s.exposed (.normal d,t) := by
  rw [action,Runs.bind_iff]
  constructor
  · rintro ⟨d,u,hit,done⟩; cases done; exact ⟨d,own_iff.mp hit⟩
  · exact fun ⟨d,hit⟩ => ⟨d,t,own_iff.mpr hit,.done⟩

theorem verification {p probe} :
    Runs machine (action s (.verify p k probe)) h () t ↔
      Test262.ProxyInspect.Step s h (.verify p k probe) t := by
  rw [action,Test262.ProxyInspect.Step]
  constructor
  · intro run
    obtain ⟨d,u,seen,_⟩ := phase.mp run
    exact ⟨d,u,own_iff.mp seen,(exact_run (verify_eq _ _ _ _ _)).mp run⟩
  · exact fun ⟨_,_,_,done⟩ => (exact_run (verify_eq _ _ _ _ _)).mpr done

end JsProof.JSCert.Registered.InspectTarget
