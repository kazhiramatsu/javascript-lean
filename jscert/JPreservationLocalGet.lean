import JPreservationLocalPut

/-!
The GetValue path forwards the environment lookup's post-state and
value through spec_get_value_ref_c_1. Its input and output are pinned
as well as the innermost stored field.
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

structure Query (cfg : Input) (st : St) (cx : Ctx) (a : Ty) (term result : T) : Prop where
  existsRun : ∃ (e : E (.request a)) (r : E (.reply a)),
    e.val = term ∧ r.val = result ∧ Execution.Derives cfg (.spec st cx e r)
  force : ∀ {e : E (.request a)} {r : E (.reply a)}, Execution.Derives cfg (.spec st cx e r) →
    e.val = term → r.val = result

theorem Query.iff {a : Ty} {p : E (.request a)} {r : E (.reply a)}
    (h : Query cfg st cx a x y) (code : p.val = x) :
    Execution.Derives cfg (.spec st cx p r) ↔ r.val = y := by
  refine ⟨fun run => h.force run code,?_⟩
  intro output
  obtain ⟨q,z,term,result,step⟩ := h.existsRun
  rw [show p = q from Subtype.ext (code.trans term.symm),
    show r = z from Subtype.ext (output.trans result.symm)]
  exact step

variable {post : St} {p : E (.request .t_value)} {r : Branch.Receipt}

theorem received {a : E .t_value} (state : StateOK s) (value : Value s v)
    (h : (F.out_ter_2 st a).val = normalOut s v) :
    st.val = s ∧ a.val = v := by
  have raw := Shape.read_slot (F.resvalue_value_1 a).property (.value value) state h
  have ok : a.val.ok = true := single_arg (k := "resvalue_value")
    (by rw [show op {} "resvalue_value" [a.val] = v from raw.2]; exact value.clean)
  have same : op {} "resvalue_value" [a.val] = v := raw.2
  rw [compute_eq (v := asVal a.val) r485 (single_ok ok) rfl,Shape.canonical a.property] at same
  exact ⟨raw.1,same⟩

theorem get_tail (state : StateOK t) (value : Value t v)
    (step : Execution.Derives cfg (.spec st cx p r))
    (code : p.val = .node "spec_get_value_ref_c_1" [normalOut t v]) : r.val = answer t v := by
  cases at_spec_get_value_ref_c_1 step code (quiet_normal rfl state (.value value)) with
  | red_spec_ref_get_value_ref_c_1 _ next _ item =>
    obtain ⟨same,result⟩ := received (a := item) (st := next) state value
      (singleton (unwrap r764 code).2)
    change op {} "ret" [next.val,item.val] = _
    rw [same,result]
    exact compute_eq r486 (both_ok state.clean value.clean) rfl

theorem Place.get (h : Place st.val l k) (state : StateOK post.val) (value : Value post.val v)
    (lookup : Response cfg st cx
      (.node "spec_env_record_get_binding_value" [l,k,flag strict]) (normalOut post.val v)) :
    Query cfg st cx .t_value (.node "spec_get_value" [reference l k strict]) (answer post.val v) := by
  have codeEq : (F.spec_env_record_get_binding_value_3 h.ptr (F.ref_name_1 (h.ref strict))
      (F.ref_strict_1 (h.ref strict))).val =
      .node "spec_env_record_get_binding_value" [l,k,flag strict] := by
    change op {} _ [l,op {} "ref_name" [reference l k strict],
      op {} "ref_strict" [reference l k strict]] = _
    rw [(h.projections strict).2.1,(h.projections strict).2.2]
    exact node_eq r703 (three_ok h.live_key h.name.clean (Branch.boolean_clean _))
  constructor
  · let item : E .t_value := ⟨v,value.typed⟩
    refine ⟨F.spec_get_value_1 (F.resvalue_ref_1 (h.ref strict)),F.ret_2 post item,?_,
      ret_value state value,
      .red_spec_ref_get_value_ref_c h.ptr st cx (h.ref strict) (F.out_ter_2 post item) _
        (h.base strict) ((lookup.iff codeEq).mpr (value_out state value))
        (.red_spec_ref_get_value_ref_c_1 _ _ _ item)⟩
    change op {} _ [(F.resvalue_ref_1 (h.ref strict)).val] = _
    rw [h.box]
    exact node_eq r762 (single_ok (h.clean _))
  · intro term reply step code
    cases at_spec_get_value step code (quiet rfl) with
    | red_spec_ref_get_value_value _ _ val =>
      exact False.elim (h.distinct (x := val) (singleton (unwrap r762 code).2))
    | red_spec_ref_get_value_ref_a _ _ ref _ test _ =>
      exact False.elim (h.resolved (x := ref) (singleton (unwrap r762 code).2) test)
    | red_spec_ref_get_value_ref_b_has_primitive_base _ _ _ ref _ _ test _ _ _ _
    | red_spec_ref_get_value_ref_b_has_not_primitive_base _ _ _ ref _ _ test _ _ _ _ =>
      exact False.elim (h.no_property (x := ref) (singleton (unwrap r762 code).2) test)
    | red_spec_ref_get_value_ref_c env _ _ ref o _ base read tail =>
      obtain ⟨address,name,b⟩ := h.matches (singleton (unwrap r762 code).2) base
      have mid : o.val = normalOut post.val v := by
        apply lookup.force read
        change op {} _ [env.val,(F.ref_name_1 ref).val,(F.ref_strict_1 ref).val] = _
        rw [address,name,b]
        exact node_eq r703 (three_ok h.live_key h.name.clean (Branch.boolean_clean _))
      apply get_tail state value tail
      change op {} _ [o.val] = _
      rw [mid]
      exact node_eq r764 (single_ok (normal_ok state value))

theorem Cell.get (h : Cell st.val l d k free v) (strict : Bool) :
    Query cfg st cx .t_value (.node "spec_get_value" [reference l k strict]) (answer st.val v) :=
  h.place.get h.state h.value (h.read strict)

end JsProof.JSCert.Typed.Invariant.Local
