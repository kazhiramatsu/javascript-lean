import JPreservationAbort

/-!
Evaluate and invert concrete result builders. In particular a successful
inversion of res_normal determines the normalized value even if its raw
argument was an internal integer.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s t c x y v w r : T}

theorem normalize_result (h : Result s r) : normal r = r := by cases h <;> rfl

theorem emit (hs : StateOK s) (hr : Result s r) : op {} "out_ter" [s,r] = done s r := by
  have eval : op {} "out_ter" [s,r] = done s (normal r) :=
    compute_eq r379 (both_ok hs.clean (hr.clean hs)) rfl
  rw [normalize_result hr] at eval
  exact eval

theorem value_slot (hv : Value s (asVal v)) : op {} "resvalue_value" [v] = asVal v :=
  compute_eq r485 (single_ok (asVal_clean hv.clean)) rfl

theorem emit_normal (hs : StateOK s) (hv : Normal s v) :
    op {} "out_ter" [s,op {} "res_normal" [v]] = normalOut s v := by
  have eq : op {} "res_normal" [v] = result "normal" v :=
    compute_eq r472 (single_ok (hv.clean hs)) rfl
  rw [eq]
  exact emit hs (.normal hv)

theorem emit_value (hs : StateOK s) (hv : Value s (asVal v)) :
    op {} "out_ter" [s,op {} "res_normal" [op {} "resvalue_value" [v]]] =
      normalOut s (asVal v) := by
  rw [value_slot hv]
  exact emit_normal hs (.value hv)

theorem emit_return (hs : StateOK s) (hv : Value s (asVal v)) :
    op {} "out_ter" [s,op {} "res_return" [op {} "resvalue_value" [v]]] =
      done s (result "return" (asVal v)) := by
  have eq : op {} "res_return" [asVal v] = result "return" (asVal v) :=
    compute_eq r474 (single_ok hv.clean) rfl
  rw [value_slot hv,eq]
  exact emit hs (.returned hv)

theorem emit_throw (hs : StateOK s) (hv : Value s (asVal v)) :
    op {} "out_ter" [s,op {} "res_throw" [op {} "resvalue_value" [v]]] =
      done s (result "throw" (asVal v)) := by
  have eq : op {} "res_throw" [asVal v] = result "throw" (asVal v) :=
    compute_eq r475 (single_ok hv.clean) rfl
  rw [value_slot hv,eq]
  exact emit hs (.raised hv)

theorem read_normal (h : op {} "out_ter" [t,op {} "res_normal" [x]] = normalOut s v) :
    t = s ∧ asVal x = asVal v := by
  have ok := node_inputs h
  have clean : (op {} "res_normal" [x]).ok = true := by
    simpa only [List.all_cons,List.all_nil,Bool.and_true] using
      (Bool.and_eq_true_iff.mp ok).2
  have out : op {} "out_ter" [t,op {} "res_normal" [x]] =
      done t (normal (op {} "res_normal" [x])) := compute_eq r379 ok rfl
  have arg : op {} "res_normal" [x] = result "normal" x :=
    compute_eq r472 (single_ok (single_arg clean)) rfl
  rw [out,arg] at h
  have pair := pair_args (T.node.inj h).2
  exact ⟨pair.1,congrArg (fun r => r.atN 1) pair.2⟩

theorem read_answer (h : op {} "ret" [t,x] = answer s v) : t = s ∧ x = v := by
  have val : op {} "ret" [t,x] = answer t x := compute_eq r486 (node_inputs h) rfl
  rw [val] at h
  exact pair_args (T.node.inj h).2

theorem answer_ok (hs : StateOK s) (hv : Value s (asVal x)) : (answer s x).ok = true := by
  unfold answer
  rw [T.ok]
  exact both_ok hs.clean (asVal_clean hv.clean)

theorem normal_ok (hs : StateOK s) (hv : Value s v) : (normalOut s v).ok = true :=
  Outcome.clean (.terminated hs (.normal (.value hv)))


end JsProof.JSCert.Typed.Invariant.Window
