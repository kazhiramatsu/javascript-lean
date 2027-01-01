import JPreservationLocalOps
import JPreservationLocalSelect

/-! A statement may supply an arbitrary typed output to a child judgment.
    A determined operation has a witness and constrains every such output
    without assuming it is already clean or has an anticipated shape. -/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

structure Response (cfg : Input) (st : St) (cx : Ctx) (term result : T) : Prop where
  existsRun : ∃ (e : Expression) (o : Out),
    e.val = term ∧ o.val = result ∧ Execution.Derives cfg (.expr st cx e o)
  force : ∀ {e : Expression} {o : Out}, Execution.Derives cfg (.expr st cx e o) →
    e.val = term → o.val = result

theorem Response.iff (h : Response cfg st cx x y) (code : e.val = x) :
    Execution.Derives cfg (.expr st cx e out) ↔ out.val = y := by
  refine ⟨fun run => h.force run code,?_⟩
  intro output
  obtain ⟨p,r,term,result,step⟩ := h.existsRun
  rw [show e = p from Subtype.ext (code.trans term.symm),
    show out = r from Subtype.ext (output.trans result.symm)]
  exact step

theorem returns (state : StateOK t) (val : Normal t v) (pick : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_returns" [normalOut t v]) : out.val = normalOut t v := by
  cases at_spec_returns pick code (quiet_normal rfl state val) with
  | red_spec_returns => exact singleton (unwrap r856 code).2

theorem test_eq {d : E .t_decl_env_record} {k : E .t_string} {v : E .t_bool}
    (eq : v = choose (holds (F.decl_env_record_indom_2 d k)) F.true_0 F.false_0)
    (h : Record s l d.val) (key : Name k.val) :
    v.val = flag (getKey d.val k.val != absent) := by
  have iff : holds (F.decl_env_record_indom_2 d k) ↔ getKey d.val k.val ≠ absent :=
    h.contains key
  rw [eq]
  unfold choose
  by_cases found : getKey d.val k.val = absent
  · rw [ite_eq_right (fun test => iff.mp test found),bne,(T.beq_iff _ _).mpr found]
    exact Script.Global.false_bit
  · have neq := Bool.eq_false_iff.mpr (fun same => found ((T.beq_iff _ _).mp same))
    rw [ite_eq_left (iff.mpr found),bne,neq]
    exact compute_eq (xs := []) r996 rfl rfl

theorem Record.found_only (h : Record st.val l d) (key : Name k)
    (step : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_has_binding_1" [l,k,envDecl d]) :
    out.val = normalOut st.val (flag (getKey d k != absent)) := by
  cases Script.Global.at_spec_env_record_has_binding_1 step input (quiet rfl) with
  | red_spec_env_record_has_binding_1_decl _ _ _ name cells b chosen =>
    obtain ⟨_,same,entry⟩ := triple (unwrap r707 input).2
    have cellEq := Catch.decl_same entry
    have selected := test_eq chosen (s := st.val) (l := l) (by rw [cellEq]; exact h)
      (by rw [same]; exact key)
    rw [cellEq,same] at selected
    exact Script.Global.bit_out h.state selected
  | red_spec_env_record_has_binding_1_object =>
    exact False.elim (Catch.decl_ne_object (triple (unwrap r707 input).2).2.2)

theorem Record.test (h : Record st.val l d) (key : Name k) :
    Response cfg st cx (.node "spec_env_record_has_binding" [l,k])
      (normalOut st.val (flag (getKey d k != absent))) := by
  constructor
  · let loc : E .t_env_loc := ⟨l,(h.typed st.property).1⟩
    let x : E .t_string := ⟨k,key.typed⟩
    let record : E .t_decl_env_record := ⟨d,(h.typed st.property).2⟩
    let bit := choose (holds (F.decl_env_record_indom_2 record x)) F.true_0 F.false_0
    have selected := test_eq (d := record) (k := x) (v := bit) rfl h key
    refine ⟨F.spec_env_record_has_binding_2 loc x,F.out_ter_2 st bit,
      node_eq r706 (both_ok (h.state.env_clean h.live) key.clean),
      Script.Global.bit_out h.state selected,
      .red_spec_env_record_has_binding _ _ _ _ _ (F.env_record_decl_1 record) ?_
        (.red_spec_env_record_has_binding_1_decl _ _ _ _ _ _ rfl)⟩
    change op {} "env_record_binds" [st.val,l,op {} "env_record_decl" [d]] = yes
    rw [Catch.decl_node h.bindings.valid.1]
    exact h.present
  · intro term o run code
    cases Script.Global.at_spec_env_record_has_binding run code (quiet rfl) with
    | red_spec_env_record_has_binding _ _ env x _ r look child =>
      obtain ⟨envEq,nameEq⟩ := pair_args (unwrap r706 code).2
      have lookup := Catch.read_env look
      rw [envEq,h.hit] at lookup
      have next : (F.spec_env_record_has_binding_1_3 env x r).val =
          .node "spec_env_record_has_binding_1" [l,k,envDecl d] := by
        change op {} _ [env.val,x.val,r.val] = _
        rw [envEq,nameEq,lookup]
        exact node_eq r707 (three_ok (h.state.env_clean h.live) key.clean
          (Catch.decl_clean h.bindings.valid.1))
      exact h.found_only key child next

end JsProof.JSCert.Typed.Invariant.Local
