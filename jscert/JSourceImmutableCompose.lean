import JSourceImmutableOnce

/-! The two actual writes yield the same final table as one logical immutable entry. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)

theorem Immutable.collapse (h : Record st.val l d) (key : Name k)
    (live : Typed.Invariant.Value st.val x) :
    let later := live.later (h.edited k Immutable.waiting Concrete.undef).later
    Immutable.frozen (Immutable.initial h key) key later = Immutable.frozen h key live := by
  intro later
  apply Subtype.ext
  change Local.set (Local.set st.val l d k Immutable.waiting Concrete.undef) l
    (Immutable.staged d k) k Immutable.fixed x = Local.set st.val l d k Immutable.fixed x
  have state := h.state
  generalize st.val = s at state ⊢
  obtain ⟨_,a⟩ := state.allocation
  obtain ⟨m,e,rfl⟩ := a.layout
  change frame m (putKey (putKey e l _) l
    (envDecl (putKey (Immutable.staged d k) k (pair Immutable.fixed x)))) _ = _
  rw [Catch.put_twice,Immutable.staged,Catch.put_twice]
  rfl

theorem Immutable.initialize (h : Record st.val l d) (key : Name k)
    (live : Typed.Invariant.Value st.val x) :
    Response cfg (Immutable.created h key) cx
      (.node "spec_env_record_initialize_immutable_binding" [l,k,x])
      (normalOut (Immutable.frozen h key live).val emptyRV) := by
  have later := live.later (h.edited k Immutable.waiting Concrete.undef).later
  have ready := Immutable.init (cfg:=cfg) (cx:=cx) (Immutable.initial h key) key
    (getKey_put _ _ _ _) later
  rw [Immutable.collapse] at ready
  exact ready

theorem Immutable.new_arguments (h : Record st.val l d) (key : Name k)
    (fresh : getKey d k = absent) (live : Typed.Invariant.Value st.val x) :
    Response cfg st cx (.node "spec_env_record_create_immutable_binding" [l,k])
        (normalOut (Immutable.created h key).val emptyRV) ∧
      Response cfg (Immutable.created h key) cx
        (.node "spec_env_record_initialize_immutable_binding" [l,k,x])
        (normalOut (Immutable.frozen h key live).val emptyRV) ∧
      getKey (Immutable.ready d k x) k = pair Immutable.fixed x :=
  ⟨Immutable.create h key fresh,Immutable.initialize h key live,getKey_put _ _ _ _⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.collapse
#print axioms JsProof.JSCert.Source.Immutable.initialize
#print axioms JsProof.JSCert.Source.Immutable.new_arguments
