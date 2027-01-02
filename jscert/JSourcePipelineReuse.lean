import JSourcePipelineHistory

/-!
Compile the supplied source list once and serve every request from that
same tuple of closures. The final heap still contains each distinct
function at its original address.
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

def Play (cfg : Input) (caller : Ctx) (st : St) (texts : List String) (client : Client)
    (post : St) (ys : List Flow.Val) :=
  ∃ ps fns mid, Pipe.parse texts = some ps ∧ Pipe.Creates cfg caller st ps fns mid ∧
    History cfg fns mid client post ys

structure Service (cfg : Input) (st : St) (n : Nat) (ps : List Package)
    (client : Client) (mid post : St) : Prop where
  loaded : Pipe.Loaded cfg st n ps mid
  served : Served cfg mid (n + 2 * ps.length) (Pipe.locations n ps.length) ps client post

theorem start (cfg : Input) (basis : Pipe.Basis st.val) (input : Valid st.val client)
    (alloc : Allocation st.val n) (ps : List Package) :
    ∃ mid post, Service cfg st n ps client mid post := by
  obtain ⟨mid,loaded⟩ := Pipe.load cfg basis alloc ps
  obtain ⟨post,served⟩ := serve cfg input loaded.growth loaded.resident loaded.valid loaded.final
  exact ⟨mid,post,loaded,served⟩

theorem Service.iff (h : Service cfg st n ps client mid after)
    (parsed : Pipe.parse texts = some ps) (caller : Ctx) (t : St) (ys : List Flow.Val) :
    Play cfg caller st texts client t ys ↔ t = after ∧ ys = replies ps client := by
  constructor
  · rintro ⟨qs,fns,s,valid,init,events⟩
    have eq := Option.some.inj (valid.symm.trans parsed)
    subst qs
    obtain ⟨rfl,rfl⟩ := (h.loaded.exact _ _ _).mp init
    exact (h.served.exact _ _).mp events
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,_,parsed,h.loaded.creates caller,h.served.ran⟩

theorem Service.prior (h : Service cfg st n ps client mid after) : Prior st.val after.val := by
  refine ⟨h.loaded.objects.trans h.served.prior.1,?_⟩
  intro key bound
  rw [h.served.prior.2 key (h.loaded.growth.environment key bound),h.loaded.environments]

theorem Service.reused (h : Service cfg st n ps client mid after) :
    (Pipe.locations n ps.length).Nodup ∧
    Pipe.Resident after.val (Pipe.locations n ps.length) ps ∧
    Allocation after.val (n + (2 + (replies ps client).length * 3) * ps.length) := by
  refine ⟨Pipe.distinct_locations _ _,h.loaded.resident.preserve h.served.prior.1,?_⟩
  rw [Nat.add_mul,Nat.mul_assoc,← Nat.add_assoc]
  exact h.served.counter

theorem singleton_iff (q : Query) :
    Play cfg caller st texts (.ask q fun _ => .stop) after [y] ↔
      ∃ ps fns mid, Pipe.parse texts = some ps ∧ Pipe.Creates cfg caller st ps fns mid ∧
        Pipe.Calls cfg q.caller q.receiver mid fns q.arg after y := by
  constructor
  · rintro ⟨ps,fns,s,valid,init,events⟩
    cases events with
    | ask invoke tail => cases tail; exact ⟨_,_,_,valid,init,invoke⟩
  · rintro ⟨ps,fns,s,valid,init,invoke⟩
    exact ⟨_,_,_,valid,init,.ask invoke (.stop after)⟩

theorem once_iff :
    Play cfg caller st texts (once caller x) after [y] ↔
      Executes cfg caller Pipe.receiver st texts x after y := by
  rw [once,singleton_iff]
  constructor
  · rintro ⟨ps,fns,s,valid,init,invoke⟩
    exact ⟨ps,valid,fns,s,init,invoke⟩
  · rintro ⟨ps,valid,fns,s,init,invoke⟩
    exact ⟨ps,fns,s,valid,init,invoke⟩

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.start
#print axioms JsProof.JSCert.Source.Pipeline.Service.iff
#print axioms JsProof.JSCert.Source.Pipeline.Service.prior
#print axioms JsProof.JSCert.Source.Pipeline.Service.reused
#print axioms JsProof.JSCert.Source.Pipeline.singleton_iff
#print axioms JsProof.JSCert.Source.Pipeline.once_iff
