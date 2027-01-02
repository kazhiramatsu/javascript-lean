import JModelArrayIntrinsicRevoke
import FlowClassTagDisplay

/-!
The custom getter reads the saved target on the heap just returned by
the handler. The shared proxy plan rechecks the descriptor on the heap
returned by that Get, even if the proxy was revoked during the call.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (V)
open Test262.ObjectTag (World State Response call link)
open Test262.ObjectTag.TagFlow (Code Answer plain plain_effect invalidPlan)
open Test262.ArrayIntrinsic (hooks tagger)
open Flow.Linear (machine effect sequence effect_of_implements)
open Flow (Runs)
variable {h t u : World} {f i handler target : ObjectId} {k : Key} {v : V} {r : Answer}

def Run (p : Code Answer) (h : World) (out : Response) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start p h) (Flow.VM.start (.done out.1) out.2)

theorem run_iff {p : Code Answer} {out : Response} :
    Run p h out ↔ effect p h = some out := Flow.Linear.trace_iff

def forward (f handler target : ObjectId) (k : Key) (v : V) : Code Answer :=
  (enterTrap f handler target k v).bind fun _ => plain target k v

theorem forward_effect (f handler target k v h) :
    effect (forward f handler target k v) h = ArrayIntrinsic.forward h f handler target k v := by
  rw [forward,sequence,enter_effect,ArrayIntrinsic.forward]
  cases ArrayIntrinsic.enter h f handler target k v with
  | none => rfl
  | some u => exact plain_effect target k v u

theorem forwarded : Run (forward f handler target k v) h (r,t) ↔
    ∃ u, Runs machine (enterTrap f handler target k v) h () u ∧
      Get call u target k v u.nodes.length (r,t) := by
  rw [Run,Flow.VM.execution_iff,forward,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,pre,post⟩
    rw [Flow.Linear.runs_iff,plain_effect] at post
    exact ⟨u,pre,Objects.get_iff.mpr post⟩
  · rintro ⟨u,pre,get⟩
    refine ⟨(),u,pre,?_⟩
    rw [Flow.Linear.runs_iff,plain_effect]
    exact Objects.get_iff.mp get

def reader : Flow.ProxyEffect.Reader State Empty Empty :=
  { ObjectTag.TagFlow.reader with
    trap := fun f handler target k v =>
      Flow.Linear.onBlocked (forward f handler target k v) invalidPlan}

theorem dispatch : Flow.ProxyEffect.Models machine reader hooks call where
  lookup := ObjectTag.TagFlow.models.lookup
  fire := ObjectTag.TagFlow.dispatch
  trap := by
    intro f handler target k v h r t
    rw [Flow.Linear.runs_iff]
    change effect (Flow.Linear.onBlocked (forward f handler target k v) invalidPlan) h =
      some (r,t) ↔ some ((ArrayIntrinsic.forward h f handler target k v).getD (ObjectTag.invalid h)) = _
    rw [Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,forward_effect]
    cases ArrayIntrinsic.forward h f handler target k v <;> rfl

def access (i : ObjectId) (k : Key) (recv : V) : Code Answer :=
  reader.single link k recv i

theorem reads : Flow.OrdinaryTag.Reads machine tagger access :=
  fun i k recv => Flow.ProxyEffect.single_iff dispatch k recv i

theorem access_iff : Run (access i k (.object i)) h (r,t) ↔
    ArrayIntrinsic.read h i k = some (r,t) := by
  rw [run_iff,effect_of_implements (reads i k (.object i))]
  rfl

theorem trapped {o : Object} (proxy : link h i = .live target handler)
    (base : link h target = .ordinary)
    (trap : ObjectTag.trap h handler .read = (.normal (some f),h))
    (returned : Run (forward f handler target k (.object i)) h (.normal v,u))
    (seen : u.node target = some o) :
    Run (access i k (.object i)) h (r,t) ↔
      Proxies.checked (Proxies.honorsRead v (o.own k)) u v = some (r,t) := by
  rw [run_iff,forward_effect] at returned
  rw [access_iff,ArrayIntrinsic.trap_result proxy base trap returned seen]

end JsProof.JSCert.Registered.ArrayIntrinsicVM
