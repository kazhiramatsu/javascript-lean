import JSourcePipelineReuse

/-!
The client is also a Flow action. Its continuation receives the actual
return from each round. Query.agrees ensures that the receiver of the
typed call and the Flow subject denote the same value.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipeline
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
variable {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {client : Client} {fns : List Pipe.Ref} {ys zs : List Flow.Val}
  {q : Query} {more : Flow.Val → Client} {root : T}

def interact (ps : List Package) : Client → Flow.Action (List Flow.Val)
  | .stop => Flow.Act.pure []
  | .ask q more =>
    Flow.Act.bind (run ps q.subject q.arg) fun y =>
      Flow.Act.bind (interact ps (more y)) fun ys => Flow.Act.pure (y :: ys)

theorem run_client (ps : List Package) (checked : Bool) (client : Client) (s : Flow.World) :
    Flow.Runs (machine ps checked) (interact ps client) s (.ok (replies ps client)) s := by
  induction client with
  | stop => exact .done
  | ask q more ih =>
    rw [interact]
    have ran := (run_iff ps checked q.subject q.arg s s _).mpr ⟨rfl,rfl⟩
    refine Flow.Runs.bind_iff.mpr ⟨_,_,ran,?_⟩
    exact Flow.Runs.bind_iff.mpr ⟨_,_,ih (Pipe.apply ps q.arg),.done⟩

theorem client_iff (ps : List Package) (checked : Bool) (client : Client) (s t : Flow.World) (out) :
    Flow.Runs (machine ps checked) (interact ps client) s out t ↔
      out = .ok (replies ps client) ∧ t = s := by
  have ok := run_client ps checked client s
  exact ⟨fun h => h.deterministic ok,fun h => by rw [h.1,h.2]; exact ok⟩

def MatchesClient (cfg : Input) (caller : Ctx) (st : St) (texts : List String)
    (client : Client) (s t : Flow.World) (out : Flow.Exit (List Flow.Val)) :=
  ∃ post ys, Play cfg caller st texts client post ys ∧ out = .ok ys ∧ t = s

theorem Service.matches_iff (h : Service cfg st n ps client mid after)
    (accepted : Pipe.parse texts = some ps) (caller : Ctx) (s t : Flow.World) (out) :
    MatchesClient cfg caller st texts client s t out ↔
      out = .ok (replies ps client) ∧ t = s := by
  constructor
  · rintro ⟨post,ys,events,rfl,rfl⟩
    exact ⟨congrArg Except.ok ((h.iff accepted _ _ _).mp events).2,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,(h.iff accepted _ _ _).mpr ⟨rfl,rfl⟩,rfl,rfl⟩

theorem client_agreement (cfg : Input) (accepted : Pipe.parse texts = some ps)
    (basis : Pipe.Basis st.val) (input : Valid st.val client)
    (caller : Ctx) (checked : Bool) (s t : Flow.World) (out) :
    Flow.Runs (machine ps checked) (interact ps client) s out t ↔
      MatchesClient cfg caller st texts client s t out := by
  obtain ⟨_,alloc⟩ := basis.state.allocation
  obtain ⟨_,_,h⟩ := start cfg basis input alloc ps
  exact (client_iff ps checked client s t out).trans (h.matches_iff accepted caller s t out).symm

theorem client_executable (cfg : Input) (accepted : Pipe.parse texts = some ps)
    (basis : Pipe.Basis st.val) (input : Valid st.val client) (caller : Ctx) (s : Flow.World) :
    ∃ k, ∀ fuel ≥ k, ∀ out t, Flow.run (Flow.expand (Pipe.functions 0 ps)) fuel (interact ps client) s =
      .done out t ↔ MatchesClient cfg caller st texts client s t out := by
  obtain ⟨k,large⟩ := (run_client ps false client s).complete
  refine ⟨k,fun fuel bound out t => ?_⟩
  rw [← client_agreement cfg accepted basis input caller false,client_iff]
  have eq : Flow.run (Flow.expand (Pipe.functions 0 ps)) fuel (interact ps client) s =
      .done (.ok (replies ps client)) s := large fuel bound
  rw [eq]
  exact ⟨fun h => Flow.Attempt.done.inj h.symm,fun ⟨a,b⟩ => by rw [a,b]⟩

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.run_client
#print axioms JsProof.JSCert.Source.Pipeline.client_iff
#print axioms JsProof.JSCert.Source.Pipeline.Service.matches_iff
#print axioms JsProof.JSCert.Source.Pipeline.client_agreement
#print axioms JsProof.JSCert.Source.Pipeline.client_executable
