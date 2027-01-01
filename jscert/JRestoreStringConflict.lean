import JRestoreStringConversions

/-!
The reference relation sees a value "a" at key "2147483648" on the
synthetic string object "ab". The byte substring equations at that
signed index would instead produce an empty string. The standard finds
no indexed property. The repaired leaf guard blocks this derivation.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects

def sampleText : E .t_string := ⟨units [97,98],.utf16 _ (by simp)⟩

def wrongCharacter := characterAt sampleText wrappedIndex

theorem referenceCharacter : wrongCharacter.val = .attr (StringIndex.data 97) := by
  apply characterResult (u := [97])
  change op {} "string_sub" [units [97,98],.z (-2147483648),.z 1] = _
  rw [rawSubstring]
  rfl

theorem sourceCharacter :
    sourceSub ([97,98] : List (Fin 256)) (-2147483648) 1 = [] := by
  rw [sourceSub,sourceSlice_spec,List.drop_eq_nil_of_le (by decide)]
  rfl

theorem noCharacter :
    StringIndex.property [97,98] (.string decimalUnits) = none := by
  rw [← keySpelling.2]
  exact indexAbsent _ (by decide) (by decide)

theorem characterConflict :
    wrongCharacter.val ≠ readDescriptor (StringIndex.property [97,98] (.string decimalUnits)) ∧
    wrongCharacter.val ≠ .attr (.data (.primitive (.text
      ((sourceSub ([97,98] : List (Fin 256)) (-2147483648) 1).map Fin.val))) false true false) ∧
    Execution.Guard.stringWindow sampleText.val wrappedIndex.val (.z 2) = false := by
  rw [referenceCharacter,sourceCharacter,noCharacter]
  exact ⟨nofun,nofun,guardExcludesBoundary _ _⟩

theorem referenceTail (cfg : Input) (st : E .t_state) (c : E .t_execution_ctx) :
    Typed.Derives cfg (.spec st c (F.spec_string_get_own_prop_4_2 boundaryKey sampleText)
      (F.ret_2 st wrongCharacter)) := by
  apply Typed.Derives.red_spec_object_get_own_prop_string_4 st c _ _ _ _
    (wrappedConversion cfg st c).1
  let len : E .t_int := ⟨.z 2,.integer _⟩
  have h : len.val = .z 2 := rfl
  have i : wrappedIndex.val = .z (-2147483648) := rfl
  have e : len = F.String_length_1 sampleText :=
    Subtype.ext (stringLength (u := [97,98]) (s := sampleText) rfl).symm
  exact Typed.Derives.red_spec_object_get_own_prop_string_5 st st c sampleText wrappedIndex len _ e
    (Typed.Derives.red_spec_object_get_own_prop_string_6_inbounds st c sampleText wrappedIndex len
      ((boundsGt h i).mpr (by decide)))

theorem referenceLookup (cfg : Input) {st : E .t_state} (c : E .t_execution_ctx)
    {obj : E .t_object_loc}
    (value : holds (F.object_prim_value_3 st obj sampleText))
    (absentKey : holds (F.object_property_4 st obj boundaryKey F.None_0))
    (stringKind : holds (F.object_method_4 F.object_get_own_prop__0 st obj
      F.builtin_get_own_prop_string_0))
    (safe : st.val.ok = true) :
    Typed.Derives cfg (.spec st c (F.spec_object_get_own_prop_2 obj boundaryKey)
      (F.ret_2 st wrongCharacter)) ∧
    (F.ret_2 st wrongCharacter).val =
      .node "specret_val" [st.val,.attr (StringIndex.data 97)] := by
  have eq : F.dret_2 st F.full_descriptor_undef_0 = F.ret_2 st F.full_descriptor_undef_0 := by
    apply Subtype.ext
    change op {} "dret" [st.val,atom "full_descriptor_undef"] =
      op {} "ret" [st.val,atom "full_descriptor_undef"]
    simp only [op,atom,safe,T.ok,List.all_cons,List.all_nil]
    rfl
  have lookup := Typed.Derives.red_spec_object_get_own_prop_1_default st c obj boundaryKey _ _
    absentKey (Typed.Derives.red_spec_object_get_own_prop_2_none (cfg := cfg) st c obj boundaryKey)
  rw [eq] at lookup
  have convert := wrappedConversion cfg st c
  refine ⟨?_,descriptorReturned (result := some (StringIndex.data 97)) safe referenceCharacter⟩
  exact Typed.Derives.red_spec_object_get_own_prop st c obj boundaryKey _ _ stringKind
    (Typed.Derives.red_spec_object_get_own_prop_string st c obj boundaryKey _ _ lookup
      (Typed.Derives.red_spec_object_get_own_prop_string_1_undef st st c obj boundaryKey _ _ convert.1
        (Typed.Derives.red_spec_object_get_own_prop_string_2 st st c obj boundaryKey _ _ _ convert.2
          (Typed.Derives.red_spec_object_get_own_prop_string_3_same st st c obj sampleText boundaryKey _
            value (referenceTail cfg st c)))))

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.referenceCharacter
#print axioms JsProof.JSCert.Restore.sourceCharacter
#print axioms JsProof.JSCert.Restore.noCharacter
#print axioms JsProof.JSCert.Restore.characterConflict
#print axioms JsProof.JSCert.Restore.referenceTail
#print axioms JsProof.JSCert.Restore.referenceLookup
