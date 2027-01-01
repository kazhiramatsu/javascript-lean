import JRestoreStringConflict
import JInitialProof

/-! A concrete intermediate state obtained with the existing allocation
operator. The object has the string primitive slot and string internal
method. Its null prototype and empty ordinary property set suffice for
the absent-key case. We do not assert reachability from a JS source. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects

def sampleClass : E .t_string := ⟨units [83,116,114,105,110,103],.utf16 _ (by simp)⟩

def sampleBox : E .t_object :=
  F.object_with_get_own_property_2
    (F.object_with_primitive_value_2 (F.object_new_2 F.null_0 sampleClass) sampleText)
    F.builtin_get_own_prop_string_0


def primitiveEntry := pair (atom "object_prim_value_") (present (units [97,98]))
def methodEntry := pair (atom "object_get_own_prop_") (atom "builtin_get_own_prop_string")
def rawBox (xs : List T) := T.node "object" [.obj {},sampleClass.val,ls xs]
def boxOrder (a b : T) := decide ((a.atN 0).tag ≤ (b.atN 0).tag)

theorem primitiveInstalled :
    setSlot (rawBox []) "object_prim_value_" (present (units [97,98])) = rawBox [primitiveEntry] := by
  change (if (absent == present (units [97,98])) then rawBox []
    else rawBox ([primitiveEntry].mergeSort boxOrder)) = _
  rw [List.mergeSort_singleton,ite_eq_right (by decide +kernel)]

theorem methodInstalled :
    setSlot (rawBox [primitiveEntry]) "object_get_own_prop_" (atom "builtin_get_own_prop_string") =
      rawBox [methodEntry,primitiveEntry] := by
  change (if slot (rawBox [primitiveEntry]) "object_get_own_prop_" ==
      atom "builtin_get_own_prop_string" then rawBox [primitiveEntry]
    else rawBox ([methodEntry,primitiveEntry].mergeSort boxOrder)) = _
  rw [List.mergeSort_pair,ite_eq_right (by decide +kernel),ite_eq_left (by decide +kernel)]

theorem sampleObject : sampleBox.val = rawBox [methodEntry,primitiveEntry] := by
  have p : Payload nullV := payload_literal .null
  have t : Payload (units [97,98]) := payload_literal (.text _)
  have base : (F.object_new_2 F.null_0 sampleClass).val = rawBox [] := by
    change op {} "object_new" [op {} "value_prim" [nullV],sampleClass.val] = _
    rw [p.value_prim]
    have ok : sampleClass.val.ok = true := by simp [sampleClass,units,T.ok]
    simp only [op,ok,p.1,List.all_cons,List.all_nil]
    rfl
  have prim : (F.object_with_primitive_value_2 (F.object_new_2 F.null_0 sampleClass)
      sampleText).val = rawBox [primitiveEntry] := by
    change op {} "object_with_primitive_value" [(F.object_new_2 F.null_0 sampleClass).val,
      op {} "value_prim" [op {} "prim_string" [units [97,98]]]] = _
    rw [base,t.prim_string,t.value_prim,← primitiveInstalled]
    have ok : (rawBox []).ok = true := by simp [rawBox,ls,T.ok,sampleClass,units]
    simp only [op,ok,t.1,List.all_cons,List.all_nil]
    rfl
  change op {} "object_with_get_own_property" [(F.object_with_primitive_value_2
    (F.object_new_2 F.null_0 sampleClass) sampleText).val,atom "builtin_get_own_prop_string"] = _
  rw [prim,← methodInstalled]
  have ok : (rawBox [primitiveEntry]).ok = true :=
    by simp [rawBox,ls,T.ok,sampleClass,units,primitiveEntry,pair,atom,present]
  have tag : (atom "builtin_get_own_prop_string").ok = true := by simp [atom,T.ok]
  simp only [op,ok,tag,List.all_cons,List.all_nil]
  rfl

theorem sampleBoxSafe : sampleBox.val.ok = true := by
  rw [sampleObject]
  simp [rawBox,ls,T.ok,sampleClass,units,primitiveEntry,methodEntry,pair,atom,present]

def sampleState := store (initial.replaceAt 2 (.z 2)) (loc 65537) sampleBox.val

theorem sampleAllocated :
    (F.object_alloc_2 F.state_initial_0 sampleBox).val = pair (loc 65537) sampleState := by
  change op {} "object_alloc" [initial,sampleBox.val] = _
  simp only [op,Total.initial_ok,sampleBoxSafe,List.all_cons,List.all_nil]
  rfl

theorem sampleBinding : Has (.pair .t_object_loc .t_state) (pair (loc 65537) sampleState) := by
  rw [← sampleAllocated]
  exact (F.object_alloc_2 F.state_initial_0 sampleBox).property

def sampleLocation : E .t_object_loc := ⟨loc 65537,.first sampleBinding⟩
def sampleHeap : E .t_state := ⟨sampleState,.second sampleBinding⟩

theorem sampleSafe : sampleState.ok = true := by
  refine Total.storeOK (Total.setOK 2 Total.initial_ok ?_) ?_ sampleBoxSafe ?_
  · simp [T.ok]
  · simp [loc,T.ok]
  · change 0 < 3
    decide

theorem sampleRead : getObj sampleState (loc 65537) = sampleBox.val := by
  change getKey (putKey (initial.atN 0) (loc 65537) sampleBox.val)
    (loc 65537) (.fault "dangling") = _
  rfl

theorem samplePrimitive : holds (F.object_prim_value_3 sampleHeap sampleLocation sampleText) := by
  have t : (F.value_prim_1 (F.prim_string_1 sampleText)).val = units [97,98] := by
    change op {} "value_prim" [op {} "prim_string" [units [97,98]]] = _
    have p : Payload (units [97,98]) := payload_literal (.text _)
    rw [p.prim_string,p.value_prim]
  have q : op {} "object_prim_value" [sampleState,loc 65537,units [97,98]] =
      objTest sampleState (loc 65537) "object_prim_value_" (present (units [97,98])) := by
    simp only [op,sampleSafe,List.all_cons,List.all_nil,
      show (loc 65537).ok = true by simp [loc,T.ok],
      show (units [97,98]).ok = true by simp [units,T.ok]]
    rfl
  change op {} "object_prim_value"
    [sampleState,loc 65537,(F.value_prim_1 (F.prim_string_1 sampleText)).val] = yes
  rw [t,q,objTest,sampleRead,sampleObject]
  apply (T.beq_iff _ _).mp
  decide +kernel

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.primitiveInstalled
#print axioms JsProof.JSCert.Restore.methodInstalled
#print axioms JsProof.JSCert.Restore.sampleObject
#print axioms JsProof.JSCert.Restore.sampleBoxSafe
#print axioms JsProof.JSCert.Restore.sampleAllocated
#print axioms JsProof.JSCert.Restore.sampleBinding
#print axioms JsProof.JSCert.Restore.sampleSafe
#print axioms JsProof.JSCert.Restore.sampleRead
#print axioms JsProof.JSCert.Restore.samplePrimitive
