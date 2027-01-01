import JSiteFaultSetup
import JTIntro

/-!
Countermodel for the unguarded translation. The real default define
operation returns false at a nonextensible object with no such property.
Two different object arguments can then share the very same internal
error in the expression and in its first child. The second child
returns the other location, with no allocation.
-/

namespace JsProof.JSCert.Typed.FaultCollision
open Concrete Total Total.Heap Invariant ReferenceCases
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s : State} {c : Typed.Context} {cfg : Input} {d : E .t_descriptor}

theorem stage4 (a : E .t_object_loc) (h : d.val.ok = false) :
    (F.expr_object_4_4 a prop d rest).val = .fault "expr_object_4" := by
  change op {} "expr_object_4" [a.val,prop.val,d.val,rest.val] = _
  simp [op,h]

theorem define4 (a : E .t_object_loc) (h : d.val.ok = false) :
    (F.spec_object_define_own_prop_4 a prop d F.false_0).val =
       .fault "spec_object_define_own_prop" := by
  change op {} "spec_object_define_own_prop" [a.val,prop.val,d.val,F.false_0.val] = _
  simp [op,h]

theorem reply (target : Inspect s) :
    F.dret_2 s F.full_descriptor_undef_0 = F.ret_2 s F.full_descriptor_undef_0 := by
  have hx : [s.val,F.full_descriptor_undef_0.val].all T.ok = true := by
    simp [target.clean,total_full_descriptor_undef_0.2]
  have hd : op {} "dret" [s.val,F.full_descriptor_undef_0.val] =
      T.node "specret_val" [s.val,F.full_descriptor_undef_0.val] :=
    compute_eq r175 hx rfl
  have hr : op {} "ret" [s.val,F.full_descriptor_undef_0.val] =
      T.node "specret_val" [s.val,F.full_descriptor_undef_0.val] :=
    compute_eq r486 hx rfl
  exact Subtype.ext (hd.trans hr.symm)

theorem lookup (target : Inspect s) :
    Typed.Derives cfg (.spec s c (F.spec_object_get_own_prop_2 base prop)
      (F.dret_2 s F.full_descriptor_undef_0)) :=
  .red_spec_object_get_own_prop s c base prop _ _ target.getter
    (.red_spec_object_get_own_prop_1_default s c base prop _ _ target.absent
      (.red_spec_object_get_own_prop_2_none s c base prop))

theorem reject (target : Inspect s) (d : E .t_descriptor) :
    Typed.Derives cfg (.expr s c (F.spec_object_define_own_prop_4 base prop d F.false_0)
      (answer s false)) :=
  .red_spec_object_define_own_prop s c base prop d F.false_0 _ _ target.define
    (.red_spec_object_define_own_prop_1_default s c base prop d F.false_0 _ (F.ret_2 s F.full_descriptor_undef_0)
      (by rw [← reply target]; exact lookup target)
      (.red_spec_object_define_own_prop_2 s s c base prop d F.false_0 F.full_descriptor_undef_0 _ _
        target.sealed
        (.red_spec_object_define_own_prop_3_undef_false s c base prop d F.false_0 _
          (.red_spec_object_define_own_prop_reject s c F.false_0 _
            (.red_spec_error_or_cst_false s c F.native_error_type_0 F.false_0)))))

theorem step (target : Inspect s) (h : d.val.ok = false) (i : Nat) :
    Typed.Derives cfg (.expr s c (F.expr_object_4_4 base prop d rest) (leak s i)) := by
  have swap : F.expr_object_4_4 base prop d rest =
      F.expr_object_4_4 (pointer i) prop d rest :=
    Subtype.ext ((stage4 base h).trans (stage4 _ h).symm)
  have conceal : F.spec_object_define_own_prop_4 (pointer i) prop d F.false_0 =
      F.spec_object_define_own_prop_4 base prop d F.false_0 :=
    Subtype.ext ((define4 _ h).trans (define4 base h).symm)
  rw [swap]
  apply Typed.Derives.red_expr_object_4 s c d (pointer i) prop rest _ (answer s false)
  · rw [conceal]
    exact reject target d
  · exact .red_expr_object_5 s s c (F.resvalue_value_1 (F.false_0 : E .t_value))
      (pointer i) rest _ (.red_expr_object_1_nil s c (pointer i))

theorem both (target : Inspect s) (i : Nat) :
    Typed.Derives cfg (.expr s c (get s) (leak s i)) ∧
    Typed.Derives cfg (.expr s c (set s) (leak s i)) := by
  have hg : badGet.val.ok = false := by rw [invalid.1]; simp [T.ok]
  have hs : badSet.val.ok = false := by rw [invalid.2]; simp [T.ok]
  exact ⟨.red_expr_object_3_get s s c badGet base prop truthValue rest _ rfl (step target hg i),
    .red_expr_object_3_set s s c badSet base prop truthValue rest _ rfl (step target hs i)⟩

end JsProof.JSCert.Typed.FaultCollision
