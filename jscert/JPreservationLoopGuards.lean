import JPreservationLoop

/-!
The loop tests inspect the actual completion type and label set.
A match on a non-empty result replaces the carried value. Empty
completions retain it even after a transfer of control.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c l e p v t r out : T}

private theorem tag_iff (hr : Result s r) (k : String) :
    r.atN 0 = atom k ↔ ((r.atN 0).tag == k) = true := by
  have layout : r.atN 0 = atom (r.atN 0).tag := by cases hr <;> rfl
  rw [beq_iff_eq]
  exact ⟨fun eq => congrArg T.tag eq,fun eq => layout.trans (congrArg atom eq)⟩

theorem type_iff {x : Returned} {k : String} {a : E .t_restype}
    (state : StateOK s) (hr : Result s x.val) (key : a.val = atom k) :
    F.res_type_1 x = a ↔ ((x.val.atN 0).tag == k) = true := by
  have observed : (F.res_type_1 x).val = x.val.atN 0 :=
    compute_eq (k := "res_type") r476 (single_ok (hr.clean state)) rfl
  rw [← tag_iff hr]
  constructor
  · intro eq
    rw [← observed,eq,key]
  · intro eq
    exact Subtype.ext (observed.trans (eq.trans key.symm))

theorem target_iff {x : Returned} {labs : Labels}
    (state : StateOK s) (hr : Result s x.val) (valid : labs.val.ok = true) :
    holds (F.res_label_in_2 x labs) ↔ targeted labs.val x.val = true := by
  change op {} "res_label_in" [x.val,labs.val] = yes ↔ _
  rw [compute_eq (v := flag (targeted labs.val x.val)) r471 (both_ok (hr.clean state) valid) rfl]
  cases targeted labs.val x.val
  · constructor <;> intro h <;> cases h
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem skip_iff {x : Returned} {labs : Labels}
    (state : StateOK s) (hr : Result s x.val) (valid : labs.val.ok = true) :
    F.res_type_1 x = F.restype_continue_0 ∧ holds (F.res_label_in_2 x labs) ↔
    skip labs.val x.val = true := by
  rw [type_iff state hr (k := "restype_continue") (a := F.restype_continue_0) rfl,
    target_iff (labs := labs) state hr valid]
  exact Bool.and_eq_true_iff.symm

theorem stop_iff {x : Returned} {labs : Labels}
    (state : StateOK s) (hr : Result s x.val) (valid : labs.val.ok = true) :
    F.res_type_1 x = F.restype_break_0 ∧ holds (F.res_label_in_2 x labs) ↔
    stop labs.val x.val = true := by
  rw [type_iff state hr (k := "restype_break") (a := F.restype_break_0) rfl,
    target_iff (labs := labs) state hr valid]
  exact Bool.and_eq_true_iff.symm

theorem normal_iff {x : Returned} (state : StateOK s) (hr : Result s x.val) :
    F.res_type_1 x = F.restype_normal_0 ↔ ordinary x.val = true :=
  type_iff state hr (k := "restype_normal") rfl

theorem choose_eq {x : Returned} {a b : Slot} (ok : x.val.ok = true)
    (eq : a = choose (F.res_value_1 x ≠ F.resvalue_empty_0) (F.res_value_1 x) b) :
    a.val = update b.val x.val := by
  have raw : (F.res_value_1 x).val = x.val.atN 1 :=
    compute_eq (k := "res_value") r477 (single_ok ok) rfl
  have empty : F.resvalue_empty_0.val = emptyRV := rfl
  unfold update
  rw [eq]
  unfold choose
  split
  · next ne =>
    rw [raw,ite_eq_right]
    exact fun h => ne (Subtype.ext (raw.trans (((T.beq_iff _ _).mp h).trans empty.symm)))
  · next same =>
    have same := Classical.byContradiction same
    have value : x.val.atN 1 = emptyRV := raw.symm.trans ((congrArg Subtype.val same).trans empty)
    rw [ite_eq_left ((T.beq_iff _ _).mpr value)]

theorem pending_caught :
    caught (pending l e p v t r) = (stop l r || skip l r) := by
  change (((r.atN 0).tag == "restype_break" || (r.atN 0).tag == "restype_continue") &&
    targeted l r) = _
  unfold stop skip
  cases (r.atN 0).tag == "restype_break" <;>
    cases (r.atN 0).tag == "restype_continue" <;> cases targeted l r <;> rfl

end JsProof.JSCert.Typed.Invariant.Loop
