import JRestoreStringHeap

/-! A complete, finite reference derivation from an allocated string box
and the decimal key. The observations distinguish a missing property,
an empty string, and a property containing the first character. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects

theorem sampleMethod :
    holds (F.object_method_4 F.object_get_own_prop__0 sampleHeap sampleLocation
      F.builtin_get_own_prop_string_0) := by
  have q : op {} "object_method" [atom "object_get_own_prop_",sampleState,loc 65537,
      atom "builtin_get_own_prop_string"] =
      objTest sampleState (loc 65537) "object_get_own_prop_" (atom "builtin_get_own_prop_string") := by
    have tag (s : String) : (atom s).ok = true := by simp [atom,T.ok]
    simp only [op,sampleSafe,List.all_cons,List.all_nil,tag,
      show (loc 65537).ok = true by simp [loc,T.ok]]
    rfl
  change op {} "object_method" [atom "object_get_own_prop_",sampleState,loc 65537,
    atom "builtin_get_own_prop_string"] = yes
  rw [q,objTest,sampleRead,sampleObject]
  apply (T.beq_iff _ _).mp
  decide +kernel

/- Match the primitive case tree generated for JStore.heapOps. -/
set_option backward.match.sparseCases true in
theorem sampleAbsent : holds (F.object_property_4 sampleHeap sampleLocation boundaryKey F.None_0) := by
  have q : op {} "object_property" [sampleState,loc 65537,units decimalUnits,absent] =
      (compute {} "object_property" [sampleState,loc 65537,units decimalUnits,absent]).getD
        (.fault "object_property") := by
    have tag : absent.ok = true := by simp [absent,atom,T.ok]
    simp only [op,sampleSafe,List.all_cons,List.all_nil,tag,
      show (loc 65537).ok = true by simp [loc,T.ok],
      show (units decimalUnits).ok = true by simp [units,T.ok]]
    rfl
  change op {} "object_property" [sampleState,loc 65537,units decimalUnits,absent] = yes
  have h (s l : T) (u : List Nat) (x : T) :
      heapOps "object_property" [s,l,units u,x] =
        (match (getObj s l).atN 0 with
         | .obj o => some (flag (opt T.attr (o.own (.string u)) == x))
         | _ => some no) := by rfl
  rw [q,compute,h,sampleRead,sampleObject]
  rfl

/-- No object facts, type successes or numeric conversion hypotheses are
assumed. This is a spec-object-get-own-prop query, not a full script. -/
theorem referenceCounterexample (cfg : Input) (c : E .t_execution_ctx) :
    Typed.Derives cfg (.spec sampleHeap c (F.spec_object_get_own_prop_2 sampleLocation boundaryKey)
      (F.ret_2 sampleHeap wrongCharacter)) ∧
    (F.ret_2 sampleHeap wrongCharacter).val =
      .node "specret_val" [sampleHeap.val,.attr (StringIndex.data 97)] ∧
    StringIndex.property [97,98] (.string decimalUnits) = none ∧
    wrongCharacter.val ≠ readDescriptor (StringIndex.property [97,98] (.string decimalUnits)) ∧
    Execution.Guard.stringWindow sampleText.val wrappedIndex.val (.z 2) = false := by
  have old := referenceLookup cfg c samplePrimitive sampleAbsent sampleMethod sampleSafe
  exact ⟨old.1,old.2,noCharacter,characterConflict.1,characterConflict.2.2⟩

/-- The repaired guard preserves both the first element and the
end-of-string absence in this very same heap. -/
theorem matchedEndpoints (cfg : Input) (c : E .t_execution_ctx) :
    let len : E .t_int := ⟨.z 2,.integer _⟩
    let first : E .t_int := ⟨.z 0,.integer _⟩
    commonLookup cfg sampleHeap c sampleText first len (characterAt sampleText first) ∧
    (characterAt sampleText first).val = .attr (StringIndex.data 97) ∧
    commonLookup cfg sampleHeap c sampleText len len F.full_descriptor_undef_0 := by
  intro len first
  have n : len.val = .z 2 := rfl
  have i : first.val = .z 0 := rfl
  have gt := (boundsGt n i).mpr (by decide)
  have le := (boundsLe n n).mpr (by decide)
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · exact Execution.Derives.red_spec_object_get_own_prop_string_6_inbounds
      sampleHeap c sampleText first len gt rfl
  · exact Typed.Derives.red_spec_object_get_own_prop_string_6_inbounds
      sampleHeap c sampleText first len gt
  · exact characterWithin (u := [97,98]) (i := 0) rfl rfl (by decide)
  · exact Execution.Derives.red_spec_object_get_own_prop_string_6_outofbounds
      sampleHeap c sampleText len len le rfl
  · exact Typed.Derives.red_spec_object_get_own_prop_string_6_outofbounds
      sampleHeap c sampleText len len le

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.sampleMethod
#print axioms JsProof.JSCert.Restore.sampleAbsent
#print axioms JsProof.JSCert.Restore.referenceCounterexample
#print axioms JsProof.JSCert.Restore.matchedEndpoints
