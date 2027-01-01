import JPreservationResult

/-!
GetValue on non-reference inputs. The input of every overlapping
reference rule must pass a real reference guard. In particular, the
environment guard cannot pass merely because both sides failed.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s t c v x y e out o : T}

theorem get_value_action :
    Agrees s c (op {} "spec_get_value" [op {} "resvalue_value" [v]]) (op {} "ret" [s,v]) := by
  refine onNode .get [op {} "resvalue_value" [v]] r762 ?_
  intro ys post hs _ pred args
  cases pred with
  | @get x hv =>
    have eq := singleton args
    have ok : (op {} "resvalue_value" [v]).ok = true := by rw [eq]; exact asVal_clean hv.clean
    have clean := single_arg ok
    have val : op {} "resvalue_value" [v] = asVal v := compute_eq r485 (single_ok clean) rfl
    have h : op {} "ret" [s,v] = answer s v := compute_eq r486 (both_ok hs.clean clean) rfl
    refine ⟨v,h,?_⟩
    rw [← eq,val,idempotent]

private theorem no_ref_args (h : Value s (asVal v)) : v.atN 0 = .fault "index" := by
  obtain ⟨z,eq⟩ := h.raw
  cases v <;> first | rfl | cases eq

private theorem no_ref_action
    (blocked : v.ok = true → v.atN 0 = .fault "index" → False) :
    Agrees s c (op {} "spec_get_value" [op {} "resvalue_ref" [v]]) o := by
  refine onNode .get [op {} "resvalue_ref" [v]] r762 ?_
  intro ys post _ _ pred args
  cases pred with
  | @get x hv =>
    have eq := singleton args
    have ok : (op {} "resvalue_ref" [v]).ok = true := by rw [eq]; exact asVal_clean hv.clean
    have clean := single_arg ok
    have val : op {} "resvalue_ref" [v] = asVal v := compute_eq r484 (single_ok clean) rfl
    rw [← eq,val,idempotent] at hv
    exact False.elim (blocked clean (no_ref_args hv))

theorem no_unresolvable_action (test : op {} "ref_is_unresolvable" [v] = yes) :
    Agrees s c (op {} "spec_get_value" [op {} "resvalue_ref" [v]]) o := by
  apply no_ref_action
  intro clean missing
  have run : op {} "ref_is_unresolvable" [v] =
      flag (v.atN 0 == .node "ref_base_type_value" [undef]) :=
    compute_eq r461 (single_ok clean) rfl
  rw [run,missing] at test
  cases test

theorem no_property_action (test : op {} "ref_is_property" [v] = yes) :
    Agrees s c (op {} "spec_get_value" [op {} "resvalue_ref" [v]]) o := by
  apply no_ref_action
  intro clean missing
  have run : op {} "ref_is_property" [v] =
      flag ((v.atN 0).tag == "ref_base_type_value" && (v.atN 0).atN 0 != undef) :=
    compute_eq r460 (single_ok clean) rfl
  rw [run,missing] at test
  cases test

theorem no_environment_action
    (test : op {} "ref_base" [v] = op {} "ref_base_type_env_loc" [y]) :
    Agrees s c (op {} "spec_get_value" [op {} "resvalue_ref" [v]]) o := by
  apply no_ref_action
  intro clean missing
  have run : op {} "ref_base" [v] = v.atN 0 := compute_eq r453 (single_ok clean) rfl
  rw [run,missing] at test
  cases eq : y.ok with
  | true =>
    rw [node_eq r454 (single_ok eq)] at test
    cases test
  | false =>
    have bad : op {} "ref_base_type_env_loc" [y] = .fault "ref_base_type_env_loc" :=
      by simp [op,eq]
    rw [bad] at test
    exact (by decide : ("index" : String) ≠ "ref_base_type_env_loc") (T.fault.inj test)

theorem read_result_action (next : Agrees t c (op {} "spec_get_value" [x]) o) :
    Agrees s c (op {} "spec_expr_get_value_1" [op {} "out_ter" [t,op {} "res_normal" [x]]]) o := by
  refine onNode .readResult [op {} "out_ter" [t,op {} "res_normal" [x]]] r725 ?_
  intro ys post hs hc pred args
  cases pred with
  | @readResult v hv =>
    obtain ⟨rfl,eq⟩ := read_normal (singleton args)
    rw [Value_asVal hv] at eq
    have raw : Value t (asVal x) := eq.symm ▸ hv
    have step := next hs hc (.get raw) (node_eq r762 (single_ok (asVal_clean raw.clean)))
    rwa [eq] at step

theorem read_action (first : Agrees s c e out)
    (next : Agrees s c (op {} "spec_expr_get_value_1" [out]) o) :
    Agrees s c (op {} "spec_expr_get_value" [e]) o := by
  refine onNode .read [e] r724 ?_
  intro ys post hs hc pred args
  cases pred with
  | @read atom v h =>
    have eq := singleton args
    subst atom
    have val := h.value hc
    have run := h.predict hs hc first
    rw [run] at next
    exact next hs hc (.readResult val) (node_eq r725 (single_ok (normal_ok hs val)))


end JsProof.JSCert.Typed.Invariant.Window
