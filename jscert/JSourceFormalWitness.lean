import JSourceFormalLookup

/-! Witnesses for the existing and new binding clauses use actual values from the argument list. -/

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

variable {bit : Bool} {name : T}

variable {arg : E .t_value} {remaining : E (.seq .t_value)}

def Formal.Supplies (args : E (.seq .t_value)) (arg : E .t_value)
    (remaining : E (.seq .t_value)) : Prop :=
  (args = F.nil_0 ∧ arg = F.value_prim_1 F.undef_0 ∧ remaining = F.nil_0) ∨
    args = F.sym47 arg remaining

theorem Formal.Setup.run (h : Formal.Setup cfg st cx l k x strict bit mid post)
    (supply : Formal.Supplies args arg remaining) (input : arg.val = x) :
    Execution.Derives cfg (.expr st cx
      (F.spec_binding_inst_formal_params_4 args h.place.ptr (F.sym47 h.place.key F.nil_0)
        (Branch.bit strict)) (F.out_void_1 post)) := by
  have write := h.set.run remaining (env:=h.place.ptr) (key:=h.place.key) rfl rfl input
  cases bit with
  | true =>
    have fixed := h.present rfl
    subst mid
    exact .red_spec_binding_inst_formal_params_non_empty _ _ _ _ _ _ _ _ _ _ _ supply
      (Asked.run h.asked h.place Formal.true_bit)
      (.red_spec_binding_inst_formal_params_1_declared _ _ _ _ _ _ _ _ _ _ write)
  | false =>
    refine .red_spec_binding_inst_formal_params_non_empty _ _ _ _ _ _ _ _ _ _ _ supply
      (Asked.run (answer:=F.false_0) h.asked h.place false_bit)
      (.red_spec_binding_inst_formal_params_1_not_declared _ _ _ _ _ _ _ _ _ _
        (F.out_void_1 mid) ?_ (.red_spec_binding_inst_formal_params_2 _ _ _ _ _ _ _ _ _ _ write))
    apply ((h.create rfl).iff ?_).mpr (Catch.void_eq h.set.place.state)
    change op {} _ [l,k,(F.None_0 (a:=.t_bool)).val] = _
    rw [Formal.none]
    exact node_eq r695 (three_ok h.place.live_key h.place.name.clean
      (Typed.Invariant.Source.clean (.none (a:=.t_bool))))

def Formal.first (a : T) := a.args.head?.getD Concrete.undef

theorem Formal.Supplies.first (h : Formal.Supplies args arg remaining)
    (ok : args.val.ok = true) : arg.val = Formal.first args.val := by
  rcases h with ⟨rfl,rfl,rfl⟩|rfl
  · rw [nil_eq]
    exact WithStmt.undef_value
  · have list : (F.sym47 arg remaining).val = ls (arg.val :: remaining.val.args) :=
      compute_eq r47 (inputs ok) rfl
    rw [list]
    rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.Setup.run
#print axioms JsProof.JSCert.Source.Formal.Supplies.first
