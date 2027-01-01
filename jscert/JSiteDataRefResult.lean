import JSiteDataRef
import JSiteDataRefSelect
import JPreservationGlobalLayout

/-!
A successful terminal value has a canonical result and a canonical
GetValue reply. These equalities concern representation, without an
assumption that the host's stored value is a well-formed ES5 datum.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRef
open Concrete Total Total.Heap Values Window
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {v : Objects.Value} {x : E .t_value} {code goal u : T}

theorem quiet_result (seen : outAt code = present (normalOut goal u)) : ¬ Routing.Bypass code := by
  rintro ⟨o,found,abrupt⟩
  have same := singleton (T.node.inj (found.symm.trans seen)).2
  have h : op {} "abort" [o.val] = yes := abrupt
  have ok := Site.first (Site.inputs "abort" [o.val] (Site.positive abrupt))
  rw [same] at ok
  rw [same,compute_eq (v:=no) r74 (single_ok ok) rfl] at h
  cases h

theorem normal_clean (hs : s.val.ok = true) (v : Objects.Value) :
    (normalOut s.val (.val v)).ok = true := by
  simp [normalOut,done,result,atom,emptyLab,T.ok,asVal,hs]

theorem return_eq (hs : s.val.ok = true) (eq : x.val = .val v) :
    (F.ret_2 s x).val = answer s.val (.val v) := by
  change op {} "ret" [s.val,x.val] = _
  rw [eq]
  exact compute_eq r486 (both_ok hs (by simp [T.ok])) rfl

theorem out_eq (hs : s.val.ok = true) (eq : x.val = .val v) :
    (F.out_ter_2 s x).val = normalOut s.val (.val v) := by
  change op {} "out_ter" [s.val,op {} "res_normal" [op {} "resvalue_value" [x.val]]] = _
  rw [eq,compute_eq (v:=.val v) (xs:=[.val v]) r485 (by simp [T.ok]) rfl,
    compute_eq (v:=result "normal" (.val v)) (xs:=[.val v]) r472 (by simp [T.ok]) rfl]
  exact compute_eq r379 (both_ok hs (by simp [result,atom,emptyLab,T.ok,asVal])) rfl

theorem out_received (h : (F.out_ter_2 t x).val = normalOut goal (.val v)) :
    t.val = goal ∧ x.val = .val v := by
  have ready := node_inputs (k:="out_ter") (xs:=[t.val,(F.res_normal_1 (F.resvalue_value_1 x)).val]) h
  have boxed := single_arg (k:="res_normal") (v:=(F.resvalue_value_1 x).val)
    (Site.first (Site.rest ready))
  obtain ⟨y,eq⟩ := Stored.typed x.property (single_arg (k:="resvalue_value") boxed)
  have slots := pair_args (T.node.inj ((out_eq (Site.first ready) eq).symm.trans h)).2
  exact ⟨slots.1,eq.trans (congrArg (fun z : T => z.atN 1) slots.2)⟩

theorem resume {cfg : Input} {ctx : Typed.Context} {p : E (.request .t_value)}
    {r : E (.reply .t_value)} (hs : t.val.ok = true)
    (run : Execution.Derives cfg (.spec s ctx p r))
    (shape : p.val = .node "spec_get_value_ref_b_1" [normalOut t.val (.val v)]) :
    r.val = answer t.val (.val v) := by
  cases Steps.at_spec_get_value_ref_b_1 run shape (quiet_result rfl) with
  | red_spec_ref_get_value_ref_b_1 _ later _ val =>
    obtain ⟨same,eq⟩ := out_received (t:=later) (x:=val) (singleton (unwrap r763 shape).2)
    have equal : later = t := Subtype.ext same
    subst later
    exact return_eq hs eq

end JsProof.JSCert.Typed.Invariant.PropertyRef
