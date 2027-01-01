import JSiteTypedSteps

/-!
Only typed operations producing a tracked type require a transfer rule.
The catch-all branches are proved by reduction of 'tracked', never by
hypothesizing a return shape. A future operation returning one of those
types will fail to elaborate here until its behavior is proved.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects SiteModel
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option backward.match.sparseCases false

theorem signatures {k ts s} (sig : Signature k ts s) : Produces k ts s := by
  cases sig with
  | group0 h =>
    cases h with
    | sym38 => exact snocRule
    | sym41 => exact appendRule r41 (fun _ _ => rfl)
    | LibList_append_2 => exact appendRule r67 (fun _ _ => rfl)
    | sym42 => exact pairRule
    | _ => exact unrelated rfl
  | group1 h =>
    cases h with
    | None_0 => exact noneRule
    | Some_1 => exact someRule
    | attributes_accessor_intro_4 => exact accessor
    | attributes_accessor_of_attributes_data_1 => exact swapAccessor
    | attributes_accessor_of_descriptor_1 => exact accessorFromDescriptor
    | attributes_data_intro_4 => exact data
    | attributes_data_intro_all_true_1 => exact fresh
    | attributes_data_intro_constant_1 => exact constant
    | attributes_data_of_attributes_accessor_1 => exact swapData
    | attributes_data_of_descriptor_1 => exact dataFromDescriptor
    | attributes_data_with_value_2 => exact changeData
    | attributes_data_with_writable_2 => exact changeWrite
    | _ => exact unrelated rfl
  | group2 h =>
    cases h with
    | attributes_update_2 => exact update
    | attributes_with_configurable_2 => exact changeConfig
    | _ => exact unrelated rfl
  | group4 h =>
    cases h with
    | nil_0 => exact nilRule
    | _ => exact unrelated rfl
  | group5 h =>
    cases h with
    | ref_create_env_loc_3 => exact envRef
    | ref_create_value_3 => exact valueRef
    | res_break_1 => exact breakRes
    | res_continue_1 => exact continueRes
    | res_empty_0 => exact emptyRes
    | res_intro_3 => exact fullRes
    | _ => exact unrelated rfl
  | group6 h =>
    cases h with
    | res_normal_1 => exact normalRes
    | res_overwrite_value_if_empty_2 => exact overwriteRes
    | res_return_1 => exact returnRes
    | res_throw_1 => exact throwRes
    | unsome_default_2 => exact unboxRule
    | sym47 => exact consRule
    | _ => exact unrelated rfl
  | group8 h =>
    cases h with
    | attributes_accessor_of_1 => exact eraseAccessor
    | attributes_data_of_1 => exact eraseData
    | _ => exact unrelated rfl
  | group3 h => cases h <;> exact unrelated rfl
  | group7 h => cases h <;> exact unrelated rfl
  | group9 h => cases h <;> exact unrelated rfl
  | group10 h => cases h <;> exact unrelated rfl
  | group11 h => cases h <;> exact unrelated rfl
  | group12 h => cases h <;> exact unrelated rfl
  | group13 h => cases h <;> exact unrelated rfl
  | group14 h => cases h <;> exact unrelated rfl
  | group15 h => cases h <;> exact unrelated rfl
  | group16 h => cases h <;> exact unrelated rfl
  | group17 h => cases h <;> exact unrelated rfl
  | group18 h => cases h <;> exact unrelated rfl
  | group19 h => cases h <;> exact unrelated rfl
  | group20 h => cases h <;> exact unrelated rfl
  | group21 h => cases h <;> exact unrelated rfl
  | group22 h => cases h <;> exact unrelated rfl
  | group23 h => cases h <;> exact unrelated rfl
  | group24 h => cases h <;> exact unrelated rfl
  | group25 h => cases h <;> exact unrelated rfl
  | group26 h => cases h <;> exact unrelated rfl
  | group27 h => cases h <;> exact unrelated rfl
  | group28 h => cases h <;> exact unrelated rfl
  | group29 h => cases h <;> exact unrelated rfl
  | group30 h => cases h <;> exact unrelated rfl
  | group31 h => cases h <;> exact unrelated rfl

theorem typed {a x} (h : Has a x) : Stable a x := by
  induction h using Has.rec (motive_2 := fun ts xs _ => Many ts xs) with
  | apply sig _ h => exact signatures sig h
  | first _ h => exact (h _ _ rfl).1
  | second _ h => exact (h _ _ rfl).2
  | unbox _ h => exact h _ (List.mem_singleton_self _)
  | member _ pos h => exact h.2 _ pos
    -- The sequence stores its elements even if the full list isn't clean.
  | own _ _ _ => exact makeAttr _
  | data v w e c => exact makeData v w e c
  | accessor g s e c => exact makeAccessor g s e c
  | nil => exact .nil
  | cons _ _ x t => exact .cons x t
  | _ => exact True.intro

theorem refFits (x : E .t_ref) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨a,b,c,e⟩ := typed x.property ok
  unfold Site.Fits
  rw [e] at ok ⊢
  apply rep_iff.mpr
  refine ⟨ok,⟨rfl,rfl⟩,?_⟩
  have tag : route "ref" 3 ≠ some ("ref",3,"node") := by decide +kernel
  intro _ _ edge
  cases edge with
  | operand _ _ hit => exact False.elim (tag hit)

theorem resFits (x : E .t_res) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨a,b,c,e⟩ := typed x.property ok
  unfold Site.Fits
  rw [e] at ok ⊢
  apply rep_iff.mpr
  refine ⟨ok,⟨rfl,rfl⟩,?_⟩
  have tag : route "res" 3 ≠ some ("res",3,"node") := by decide +kernel
  intro _ _ edge
  cases edge with
  | operand _ _ hit => exact False.elim (tag hit)

theorem attrFits (x : E .t_attributes) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨a,e⟩ := typed x.property ok
  unfold Site.Fits
  rw [e]
  exact .attr _

theorem dataFits (x : E .t_attributes_data) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨v,w,e,c,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact Site.dataRep v w e c

theorem accessorFits (x : E .t_attributes_accessor) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨g,s,e,c,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq]
  exact Site.accessorRep g s e c

end JsProof.JSCert.Typed.Stored

namespace JsProof.JSCert.Typed.Stored
open Concrete Total

/-- Cleanliness is essential, even for a tracked sort. This raw value
exists by applying the well-typed but invalid Boolean accessor operation.
This counterexample alone does not show reachability of a rule. -/
theorem trackedFault :
    ∃ x : E .t_attributes_accessor, Stable .t_attributes_accessor x.val ∧
      x.val = .fault "attributes_accessor_intro" ∧ ¬ Site.Fits x := by
  obtain ⟨v,b,_,_,err⟩ := invalidAccessor
  let x := F.attributes_accessor_intro_4 v v b b
  refine ⟨x,typed x.property,err,fun rep => ?_⟩
  have ok : (F.attributes_accessor_intro_4 v v b b).val.ok = true := SiteModel.Rep.clean rep
  rw [err] at ok
  simp [T.ok] at ok

end JsProof.JSCert.Typed.Stored
