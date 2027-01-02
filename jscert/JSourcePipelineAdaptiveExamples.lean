import JSourcePipelineExamples
import JSourcePipelineAdaptive

/-!
One client forwards a truthy result to the same pipeline and stops on a
falsy result. The number of calls is derived from the earlier response.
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

open Pipe (keep reset)

def echo (caller : Ctx) (x : Flow.Val) : Client :=
  .ask (request caller x) fun y => if Flow.truth y then once caller y else .stop

theorem echo_valid (caller : Ctx) (ok : Invariant.Value st.val (.val x)) :
    Valid st.val (echo caller x) := by
  refine ⟨(valid_once caller ok).1,ok,?_⟩
  intro y live
  change Valid st.val (if Flow.truth y then once caller y else .stop)
  split
  · exact valid_once caller live
  · trivial

theorem shared_echo (cfg : Input) (caller : Ctx) (prior : Allocation F.state_initial_0.val n) :
    ∃ post,
      Play cfg caller F.state_initial_0 [keep.text] (echo caller (.object 21)) post [.object 21,.object 21] ∧
      Pipe.Resident post.val (Pipe.locations n 1) [keep] ∧ Allocation post.val (n + 8) ∧
      getObj post.val (loc 21) = getObj F.state_initial_0.val (loc 21) := by
  have live := initial_typed_state.builtin (i := 21) (by decide +kernel)
  have valid := echo_valid (st := F.state_initial_0) (x := .object 21) caller (.object live)
  obtain ⟨mid,post,h⟩ := start cfg Pipe.basis valid prior [keep]
  obtain ⟨_,resident,allocated⟩ := h.reused
  exact ⟨post,(h.iff ((Pipe.parse_iff _ [keep]).mpr rfl) caller _ _).mpr ⟨rfl,rfl⟩,
    resident,allocated,h.prior.1 _ live⟩

theorem different_rounds (cfg : Input) (caller : Ctx) :
    ∃ a b, Play cfg caller F.state_initial_0 [keep.text] (echo caller (Flow.flag true)) a
        [Flow.flag true,Flow.flag true] ∧
      Play cfg caller F.state_initial_0 [reset.text] (echo caller (Flow.flag true)) b [Flow.flag false] ∧
      Visible F.state_initial_0.val a.val b.val ∧ a.val.atN 2 ≠ b.val.atN 2 := by
  obtain ⟨n,prior⟩ := Pipe.basis.state.allocation
  have valid := echo_valid (st := F.state_initial_0) (x := Flow.flag true) caller (.primitive (.boolean true))
  obtain ⟨_,a,l⟩ := start cfg Pipe.basis valid prior [keep]
  obtain ⟨_,b,r⟩ := start cfg Pipe.basis valid prior [reset]
  refine ⟨a,b,(l.iff ((Pipe.parse_iff _ [keep]).mpr rfl) caller _ _).mpr ⟨rfl,rfl⟩,
    (r.iff ((Pipe.parse_iff _ [reset]).mpr rfl) caller _ _).mpr ⟨rfl,rfl⟩,visible l.prior r.prior,?_⟩
  have lc : Allocation a.val (n + 8) := l.reused.2.2
  have rc : Allocation b.val (n + 5) := r.reused.2.2
  intro eq
  rw [lc.counter,rc.counter,index_inj] at eq
  omega

theorem equivalent_clients (cfg : Input) :
    SameClients cfg [reset.text,reset.text] [reset.text] ∧
    SameClients cfg [Pipe.produce.text,reset.text] [Param.constantFalse] :=
  ⟨(doubled cfg).clients,(fused_constant cfg).clients⟩

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.echo_valid
#print axioms JsProof.JSCert.Source.Pipeline.shared_echo
#print axioms JsProof.JSCert.Source.Pipeline.different_rounds
#print axioms JsProof.JSCert.Source.Pipeline.equivalent_clients
