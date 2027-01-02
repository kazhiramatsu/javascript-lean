import JSourceImmutableInitialize

/-! The initialized location cannot pass either creation guard again. Other writable cells survive each transition. -/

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

theorem Immutable.once (h : Record st.val l d) (key : Name k)
    (live : Typed.Invariant.Value st.val x) (later : Typed.Invariant.Value (Immutable.frozen h key live).val y)
    (code : e.val = .node "spec_env_record_initialize_immutable_binding" [l,k,y]) :
    ¬ Execution.Derives cfg (.expr (Immutable.frozen h key live) cx e out) := by
  intro run
  obtain ⟨_,eq⟩ := (Immutable.force (Immutable.final h key live) key later run code).1
  rw [Immutable.ready,getKey_put] at eq
  have same := (pair_args (T.node.inj eq).2).1
  exact (by decide : ("mutability_immutable" : String) ≠ "mutability_uninitialized_immutable")
    (T.node.inj same).1

theorem Immutable.no_create (h : Record st.val l d) (key : Name k)
    (live : Typed.Invariant.Value st.val x)
    (code : e.val = .node "spec_env_record_create_immutable_binding" [l,k]) :
    ¬ Execution.Derives cfg (.expr (Immutable.frozen h key live) cx e out) := by
  intro run
  have eq := (Immutable.require (Immutable.final h key live) key run code).1
  rw [Immutable.ready,getKey_put] at eq
  exact (by decide : ("," : String) ≠ "None") (T.node.inj eq).1

theorem Immutable.retained (cell : Cell st.val l d a free y) (key : Name k)
    (ne : a ≠ k) (live : Typed.Invariant.Value st.val x) :
    let h := cell.toRecord
    Cell (Immutable.created h key).val l (Immutable.staged d k) a free y ∧
      Cell (Immutable.frozen h key live).val l (Immutable.ready d k x) a free y :=
  ⟨⟨Immutable.initial cell.toRecord key,
      (getKey_other cell.bindings.unique ne _ _).trans cell.value_at⟩,
    ⟨Immutable.final cell.toRecord key live,
      (getKey_other cell.bindings.unique ne _ _).trans cell.value_at⟩⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.once
#print axioms JsProof.JSCert.Source.Immutable.no_create
#print axioms JsProof.JSCert.Source.Immutable.retained
