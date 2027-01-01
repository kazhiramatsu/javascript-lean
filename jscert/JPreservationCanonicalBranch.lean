import JPreservationCanonical

/-!
Recover the actual typed GetValue reply before applying the conversion
rule. The query cannot be a propagated abort. Every subsequent transition
is covered by the existing checked conversion and emission stages.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
namespace Branch

variable {s : St} {c : Ctx} {p : E (.request .t_value)} {o : Receipt} {e x : T}

private theorem other_query {k : String} {xs : List T} {P : Prop}
    (r : route k xs.length = some (k,xs.length,"node"))
    (ne : k ≠ "spec_expr_get_value_conv") (code : op {} k xs = request e) : P :=
  False.elim (ne (unwrap r code).1)

private theorem no_abort {u v : T} {P : Prop}
    (guard : op {} "out_of_ext_spec" [u] = op {} "Some" [v])
    (test : op {} "abort" [v] = yes) (code : u = request e) : P := by
  have ok := single_arg (k := "abort") (v := v) (by rw [test]; exact Primitive.clean (.boolean true))
  rw [node_eq r70 (single_ok ok)] at guard
  rw [compute_eq (v := outAt u) r377 (node_inputs guard) rfl,code] at guard
  have impossible : absent = present v := guard
  exact False.elim ((by decide : ("None" : String) ≠ "Some") (T.node.inj impossible).1)

theorem query_steps (h : Trace (.spec s c p o)) (code : p.val = request e) :
    ∃ (y : Expr) (k : E .t_conv) (work : Receipt), k.val = conversion ∧ y.val = e ∧
      Trace (.spec s c (F.spec_expr_get_value_1 y) work) ∧
      Trace (.spec s c (F.spec_expr_get_value_conv_1_2 k work) o) := by
  cases h with
  | infer step proof =>
    cases step with
    | other skip =>
      change watch p.val.tag = false at skip
      rw [code] at skip
      cases skip
    | red_spec_abort _ _ _ _ _ extract guard _ =>
      exact no_abort (u := p.val) (congrArg Subtype.val extract) guard code
    | red_spec_expr_get_value_conv _ _ y k _ work =>
      change op {} "spec_expr_get_value_conv" [k.val,y.val] = _ at code
      obtain ⟨fk,expr⟩ := pair_args (unwrap r726 code).2
      exact ⟨y,k,work,fk,expr,proof _ (.head _),proof _ (.tail _ (.head _))⟩
    | red_spec_expr_get_value_conv_1 _ t _ k v _ _ =>
      exact other_query (k := "spec_expr_get_value_conv_1") (xs := [k.val,(F.ret_2 t v).val])
        r727 (by decide) code
    | red_spec_expr_get_value_conv_2 _ t _ v =>
      exact other_query (k := "spec_expr_get_value_conv_2") (xs := [(F.out_ter_2 t v).val])
        r728 (by decide) code
    | red_spec_ref_get_value_value _ _ v =>
      exact other_query (k := "spec_get_value") (xs := [(F.resvalue_value_1 v).val])
        r762 (by decide) code
    | red_spec_ref_get_value_ref_a _ _ r _ _
    | red_spec_ref_get_value_ref_b_has_primitive_base _ _ _ r _ _ _ _ _
    | red_spec_ref_get_value_ref_b_has_not_primitive_base _ _ _ r _ _ _ _ _
    | red_spec_ref_get_value_ref_c _ _ _ r _ _ _ =>
      exact other_query (k := "spec_get_value") (xs := [(F.resvalue_ref_1 r).val])
        r762 (by decide) code
    | red_spec_expr_get_value _ _ y _ _ =>
      exact other_query (k := "spec_expr_get_value") (xs := [y.val]) r724 (by decide) code
    | red_spec_expr_get_value_1 _ t _ v _ =>
      exact other_query (k := "spec_expr_get_value_1") (xs := [(F.out_ter_2 t v).val])
        r725 (by decide) code

theorem forced_all (a : Atom c.val e x) (hs : StateOK s.val) (hc : Context s.val c.val)
    (h : Trace (.spec s c p o)) (code : p.val = request e) :
    o.val = answer s.val (flag (truth x)) := by
  obtain ⟨y,k,work,fk,expr,first,second⟩ := query_steps h code
  have read : Fetch s.val c.val (.node "spec_expr_get_value" [e]) x := .read a
  have input : (F.spec_expr_get_value_1 y).val = T.node "spec_expr_get_value" [e] := by
    change op {} "spec_expr_get_value" [y.val] = _
    rw [expr]
    exact node_eq r724 (single_ok a.source.clean)
  have reply := (read.exact_all hs hc (j := .spec s c (F.spec_expr_get_value_1 y) work)
    (congrArg (Command.run s.val c.val (.request .t_value)) input) first).2.2
  have next : Check s.val c.val (op {} "spec_expr_get_value_conv_1" [k.val,work.val]) o.val :=
    verified second
  change work.val = answer s.val x at reply
  rw [fk,reply] at next
  have value := a.value hc
  have ok : (answer s.val x).ok = true := by rw [answer,T.ok]; exact both_ok hs.clean value.clean
  exact next hs hc (.got value) (node_eq r727 (both_ok conversion_clean ok))

variable {v : T} {cfg : Input} {D : Judgment → Prop}

theorem atom_iff_all {st : St} {cx : Ctx} {p : Expr} {r : Receipt}
    (atom : Atom cx.val p.val v)
    (hs : StateOK st.val) (hc : Context st.val cx.val) (project : Projects D) :
    D (.spec st cx (testInput p) r) ↔ r.val = answer st.val (flag (truth v)) := by
  constructor
  · intro d
    exact forced_all atom hs hc (project.trace d) (request_eq atom.source)
  · intro eq
    obtain ⟨q,w,same,rfl,read⟩ := atom.fetch hs hc
    cases Subtype.ext same
    have ret : r = receipt st (truth w.val) := Subtype.ext (eq.trans (receipt_eq hs _).symm)
    rw [ret]
    exact project.accept (evaluate_pair (atom.value hc) read)

theorem atomic_all {st : St} {cx : Ctx} (a : Atom cx.val x v)
    (hs : StateOK st.val) (hc : Context st.val cx.val)
    (project : Projects (Execution.Derives cfg)) :
    Test cfg st.val cx.val x st.val (truth v) := by
  obtain ⟨p,_,same,_,_⟩ := a.run hs hc
  refine ⟨hs,hc,st.property,cx.property,a.source,same ▸ p.property,hs,st.property,.refl _,?_⟩
  intro s c q o es ec ex
  cases Subtype.ext es
  cases Subtype.ext ec
  exact atom_iff_all (v := v) (by rw [ex]; exact a) hs hc project

end Branch
end JsProof.JSCert.Typed.Invariant
