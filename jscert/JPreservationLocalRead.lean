import JPreservationLocalQuery

/-!
GetBindingValue on any initialized mutable cell always observes its
stored value. A competing reading through an object record or through
an uninitialized binding would contradict the live descriptor.
-/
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

def Record.whereAt (h : Record st.val l d) : E .t_env_loc := ⟨l,(h.typed st.property).1⟩

def Record.cells (h : Record st.val l d) : E .t_decl_env_record := ⟨d,(h.typed st.property).2⟩

def Cell.key (h : Cell s l d k free v) : E .t_string := ⟨k,h.name.typed⟩

def Cell.data (h : Cell s l d k free v) : E .t_value := ⟨v,h.value.typed⟩

def marker (b : Bool) : E .t_mutability := ⟨mode b,mode_typed b⟩

theorem Record.presence (h : Record st.val l d) :
    holds (F.env_record_binds_3 st h.whereAt (F.env_record_decl_1 h.cells)) := by
  change op {} "env_record_binds" [st.val,l,op {} "env_record_decl" [d]] = yes
  rw [Catch.decl_node h.bindings.valid.1]
  exact h.present

theorem Cell.components {a : E .t_decl_env_record} {b : E .t_string}
    {mu : E .t_mutability} {val : E .t_value}
    (h : Cell s l d k free v) (keyEq : b.val = k)
    (descEq : (F.env_record_decl_1 a).val = envDecl d)
    (read : holds (F.decl_env_record_binds_4 a b mu val)) :
    mu.val = mode free ∧ val.val = v := by
  change op {} "decl_env_record_binds" [a.val,b.val,mu.val,val.val] = yes at read
  rw [Catch.decl_same descEq,keyEq] at read
  exact h.fields read

theorem Cell.read_final (h : Cell st.val l d k free v)
    (run : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_get_binding_value_1" [l,k,flag strict,envDecl d]) :
    out.val = normalOut st.val v := by
  cases at_spec_env_record_get_binding_value_1 run input (quiet rfl) with
  | red_spec_env_record_get_binding_value_1_decl_uninitialized _ _ _ _ _ _ _ _ _ read absent _ =>
    obtain ⟨_,keyEq,_,hit⟩ := Catch.quad (unwrap r704 input).2
    have modeEq := (h.components keyEq hit read).1
    exact False.elim (ready free (modeEq.symm.trans (congrArg Subtype.val absent)))
  | red_spec_env_record_get_binding_value_1_decl_initialized _ value _ _ _ _ _ _ _ read _ step =>
    obtain ⟨_,keyEq,_,hit⟩ := Catch.quad (unwrap r704 input).2
    have same : value = h.data := Subtype.ext (h.components keyEq hit read).2
    apply returns h.state (.value h.value) step
    change op {} "spec_returns" [(F.out_ter_2 st value).val] = _
    rw [same,value_out h.state (w := h.data) h.value]
    exact node_eq r856 (single_ok (normal_ok h.state h.value))
  | red_spec_env_record_get_binding_value_1_object =>
    exact False.elim (Catch.decl_ne_object (Catch.quad (unwrap r704 input).2).2.2.2)

theorem Cell.read (h : Cell st.val l d k free v) (strict : Bool) :
    Response cfg st cx (.node "spec_env_record_get_binding_value" [l,k,flag strict])
      (normalOut st.val v) := by
  constructor
  · refine ⟨F.spec_env_record_get_binding_value_3 h.whereAt h.key (Branch.bit strict),
      F.out_ter_2 st h.data, node_eq r703 (three_ok (h.state.env_clean h.live)
        h.name.clean (Primitive.clean (.boolean _))),value_out h.state h.value,
      .red_spec_env_record_get_binding_value _ _ _ _ _ _ _ h.presence ?_⟩
    exact .red_spec_env_record_get_binding_value_1_decl_initialized (marker free) h.data
      _ _ _ _ _ _ _ h.binds (fun eq => ready free (congrArg Subtype.val eq))
      (.red_spec_returns _ _ _)
  · intro term o run input
    cases at_spec_env_record_get_binding_value run input (quiet rfl) with
    | red_spec_env_record_get_binding_value record _ _ env name b _ guard child =>
      obtain ⟨whereEq,keyEq,bitEq⟩ := triple (unwrap r703 input).2
      have found := Catch.read_env guard
      rw [whereEq,h.hit] at found
      apply h.read_final (strict := strict) child
      change op {} _ [env.val,name.val,b.val,record.val] = _
      rw [whereEq,keyEq,bitEq,found]
      exact node_eq r704 (Catch.four_ok (h.state.env_clean h.live) h.name.clean
        (Primitive.clean (.boolean _)) (Catch.decl_clean h.bindings.valid.1))

end JsProof.JSCert.Typed.Invariant.Local
