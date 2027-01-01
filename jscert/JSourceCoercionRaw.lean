import JSourceCoercionFamily
import JRules

/-! The historical raw Lean translation did not insert the coercion in
the Anew guard. It cannot satisfy that guard using the concrete sort
tests. The location coercion, in contrast, preserves its representation. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total

def Binder.oldData (cfg : Input) (b : B (model cfg) "bool") : T :=
  op cfg "attributes_data_intro"
    [op cfg "undef" [],op cfg "true" [],op cfg "true" [],b.val]

theorem Binder.old_data_value (cfg : Input) (b : B (model cfg) "bool") :
    Binder.oldData cfg b = T.attr (.data .undef true true (T.same b.val yes)) := by
  obtain ⟨v,eq,clean⟩ := bool_slot cfg ⟨b.val,b.property⟩
  have ok : (b.val : T).ok = true := by rw [← eq]; exact clean.1
  have val : op cfg "undef" [] = Concrete.undef := by
    rw [routedCompute cfg [] r1012 rfl]
    rfl
  have tru : op cfg "true" [] = yes := by
    rw [routedCompute cfg [] r996 rfl]
    rfl
  let x : T := b.val
  change x.ok = true at ok
  rw [Binder.oldData,val,tru]
  rw [routedCompute cfg [Concrete.undef,yes,yes,x] r97
    (by simp only [List.all_cons,List.all_nil,ok,Concrete.undef,yes,flag,T.ok]; rfl)]
  rfl

theorem Binder.legacy_gap (cfg : Input) (b : B (model cfg) "bool") :
    ¬ ∃ d : B (model cfg) "descriptor", d.val = Binder.oldData cfg b := by
  rintro ⟨d,h⟩
  have test : sortOK "descriptor" d.val = true := d.property
  rw [h,Binder.old_data_value] at test
  simp only [sortOK,T.ok] at test
  simp (disch := decide) only [String.startsWith_string_eq_false_iff.mpr] at test
  exact Bool.noConfusion (show false = true from test)

theorem Binder.corrected_sort (cfg : Input) (b : B (model cfg) "bool") :
    sortOK "descriptor" (op cfg "descriptor_of_attributes"
      [op cfg "attributes_data_of" [Binder.oldData cfg b]]) = true := by
  rw [Binder.old_data_value]
  let a : T := .attr (.data .undef true true (T.same b.val yes))
  have clean : a.ok = true := by simp [a,T.ok]
  have raw : op cfg "attributes_data_of" [a] = a := by
    rw [routedCompute cfg [a] r100 (by simp [clean])]
    rfl
  change sortOK "descriptor" (op cfg "descriptor_of_attributes"
    [op cfg "attributes_data_of" [a]]) = true
  rw [raw,routedCompute cfg [a] r166 (by simp [clean])]
  change sortOK "descriptor" (T.fields (Fields.full (.data .undef true true (T.same b.val yes)))) = true
  simp only [sortOK,T.ok]
  simp (disch := decide) only [String.startsWith_string_eq_false_iff.mpr]
  rfl

theorem Binder.legacy_lv (cfg : Input) (s : B (model cfg) "state")
    (cx : B (model cfg) "execution_ctx") (i : Nat) :
    JSCert.Family28 (model cfg) (.expr s.val cx.val
      (op cfg "spec_function_has_instance_3" [loc i,loc i])
      (op cfg "out_ter" [s.val,op cfg "true" []])) [] :=
  JSCert.Family28.red_spec_function_has_instance_3_eq s cx ⟨loc i,by
      change sortOK "object_loc" (loc i) = true
      simp only [sortOK,loc,T.ok]
      simp (disch := decide) only [String.startsWith_string_eq_false_iff.mpr]
      rfl⟩
    ⟨loc i,by
      change sortOK "value" (loc i) = true
      simp only [sortOK,loc,T.ok]
      simp (disch := decide) only [String.startsWith_string_eq_false_iff.mpr]
      rfl⟩ rfl


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Binder.old_data_value
#print axioms JsProof.JSCert.Source.Binder.legacy_gap
#print axioms JsProof.JSCert.Source.Binder.corrected_sort
#print axioms JsProof.JSCert.Source.Binder.legacy_lv
