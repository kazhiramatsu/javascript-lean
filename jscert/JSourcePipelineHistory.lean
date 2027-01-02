import JSourcePipelineClient

/-!
Each row uses the previously created list of function locations. Exactly
three additional counter positions per stage are consumed on a call,
independent of the values or the choice of the next request.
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

inductive History (cfg : Input) (fns : List Pipe.Ref) :
    St → Client → St → List Flow.Val → Prop where
  | stop (st : St) : History cfg fns st .stop st []
  | ask {st mid post : St} {q : Query} {more : Flow.Val → Client} {y : Flow.Val} {ys : List Flow.Val}
      (invoke : Pipe.Calls cfg q.caller q.receiver st fns q.arg mid y)
      (continueWith : History cfg fns mid (more y) post ys) :
      History cfg fns st (.ask q more) post (y :: ys)

structure Served (cfg : Input) (st : St) (n : Nat) (fns : List Pipe.Ref)
    (ps : List Package) (client : Client) (post : St) : Prop where
  basis : Pipe.Basis post.val
  growth : Later st.val post.val
  prior : Prior st.val post.val
  counter : Allocation post.val (n + (replies ps client).length * (3 * ps.length))
  exact : ∀ t ys, History cfg fns st client t ys ↔ t = post ∧ ys = replies ps client

theorem History.ask_iff (step : Pipe.ExecutionTrace cfg st n fns q.receiver ps q.arg mid) :
    History cfg fns st (.ask q more) after ys ↔
      ∃ zs, ys = Pipe.apply ps q.arg :: zs ∧ History cfg fns mid (more (Pipe.apply ps q.arg)) after zs := by
  constructor
  · intro events
    cases events with
    | ask invoke tail =>
      obtain ⟨rfl,rfl⟩ := (step.exact _ _ _).mp invoke
      exact ⟨_,rfl,tail⟩
  · rintro ⟨zs,rfl,tail⟩
    exact .ask (step.ran q.caller) tail

theorem serve (cfg : Input) (input : Valid root client) (earlier : Later root st.val)
    (resident : Pipe.Resident st.val fns ps) (basis : Pipe.Basis st.val)
    (alloc : Allocation st.val n) :
    ∃ post, Served cfg st n fns ps client post := by
  induction client generalizing st n with
  | stop =>
    refine ⟨st,basis,.refl _,⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_,?_⟩
    · simpa only [replies,List.length_nil,Nat.zero_mul,Nat.add_zero] using alloc
    · intro t ys
      constructor
      · intro done; cases done; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; exact .stop _
  | ask q more ih =>
    obtain ⟨receiver,arg,good⟩ := input
    have active : Pipe.Active st q.receiver q.arg := ⟨basis,receiver.later earlier,arg.later earlier⟩
    obtain ⟨mid,step⟩ := Pipe.execute cfg resident active alloc
    obtain ⟨post,tail⟩ := ih _ (good _ (result_live ps arg)) (earlier.trans step.growth)
      (resident.preserve step.objects) step.output.basis step.final
    refine ⟨post,tail.basis,step.growth.trans tail.growth,⟨step.objects.trans tail.prior.1,?_⟩,?_,?_⟩
    · exact fun key live =>
        (tail.prior.2 key (step.growth.environment key live)).trans (step.environments key live)
    · have eq : n + (replies ps (.ask q more)).length * (3 * ps.length) =
          n + 3 * ps.length + (replies ps (more (Pipe.apply ps q.arg))).length * (3 * ps.length) := by
        simp only [replies,List.length_cons,Nat.succ_mul]
        omega
      rw [eq]
      exact tail.counter
    · intro t ys
      rw [History.ask_iff step]
      constructor
      · rintro ⟨zs,rfl,h⟩
        obtain ⟨rfl,rfl⟩ := (tail.exact _ _).mp h
        exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨_,rfl,(tail.exact _ _).mpr ⟨rfl,rfl⟩⟩

theorem Served.ran (h : Served cfg st n fns ps client after) :
    History cfg fns st client after (replies ps client) :=
  (h.exact _ _).mpr ⟨rfl,rfl⟩

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.History.ask_iff
#print axioms JsProof.JSCert.Source.Pipeline.serve
#print axioms JsProof.JSCert.Source.Pipeline.Served.ran
