import JSourceStringLookup

/-! Allocate any valid string as the same concrete string object as
the signed counterexample. Its ordinary fields are empty. The link
to the Test262 heap is an own-index observation, even when that heap
also stores a length, an unrelated written field and prototypes. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)

def ByteIndex.slotEntry (s : Text) :=
  pair (atom "object_prim_value_") (present (units s))

def ByteIndex.cell (s : Text) := rawBox [methodEntry,ByteIndex.slotEntry s]

def ByteIndex.boxed (s : Text) (ok : Text.Valid s) : E .t_object :=
  F.object_with_get_own_property_2
    (F.object_with_primitive_value_2 (F.object_new_2 F.null_0 sampleClass) (ByteIndex.asString s ok))
    F.builtin_get_own_prop_string_0

theorem ByteIndex.primitive_slot (s : Text) :
    setSlot (rawBox []) "object_prim_value_" (present (units s)) = rawBox [ByteIndex.slotEntry s] := by
  change (if (absent == present (units s)) then rawBox []
    else rawBox ([ByteIndex.slotEntry s].mergeSort boxOrder)) = _
  rw [List.mergeSort_singleton]
  exact ite_eq_right fun eq => (by decide : ("None" : String) ≠ "Some")
    (T.node.inj ((T.beq_iff _ _).mp eq)).1

theorem ByteIndex.exotic_slot (s : Text) :
    setSlot (rawBox [ByteIndex.slotEntry s]) "object_get_own_prop_"
      (atom "builtin_get_own_prop_string") = ByteIndex.cell s := by
  change (if slot (rawBox [ByteIndex.slotEntry s]) "object_get_own_prop_" ==
      atom "builtin_get_own_prop_string" then rawBox [ByteIndex.slotEntry s]
    else rawBox ([methodEntry,ByteIndex.slotEntry s].mergeSort boxOrder)) = _
  have ne : ¬ (slot (rawBox [ByteIndex.slotEntry s]) "object_get_own_prop_" ==
      atom "builtin_get_own_prop_string") = true := by
    change ¬ (slot (rawBox [primitiveEntry]) "object_get_own_prop_" ==
      atom "builtin_get_own_prop_string") = true
    decide +kernel
  have first : boxOrder methodEntry (ByteIndex.slotEntry s) = true := by
    change boxOrder methodEntry primitiveEntry = true
    decide +kernel
  rw [List.mergeSort_pair,ite_eq_right ne,ite_eq_left first]
  rfl

theorem ByteIndex.built (s : Text) (ok : Text.Valid s) :
    (ByteIndex.boxed s ok).val = ByteIndex.cell s := by
  have empty : (F.object_new_2 F.null_0 sampleClass).val = rawBox [] := by
    have p : Payload nullV := payload_literal .null
    change op {} "object_new" [op {} "value_prim" [nullV],sampleClass.val] = _
    rw [p.value_prim]
    have clean : sampleClass.val.ok = true := by simp [sampleClass,units,T.ok]
    simp only [op,clean,p.1,List.all_cons,List.all_nil]
    rfl
  have withValue : (F.object_with_primitive_value_2 (F.object_new_2 F.null_0 sampleClass)
      (ByteIndex.asString s ok)).val = rawBox [ByteIndex.slotEntry s] := by
    have p : Payload (units s) := payload_literal (.text _)
    change op {} "object_with_primitive_value" [(F.object_new_2 F.null_0 sampleClass).val,
      op {} "value_prim" [op {} "prim_string" [units s]]] = _
    rw [empty,p.prim_string,p.value_prim,← ByteIndex.primitive_slot]
    have clean : (rawBox []).ok = true := by simp [rawBox,ls,T.ok,sampleClass,units]
    simp only [op,clean,p.1,List.all_cons,List.all_nil]
    rfl
  change op {} "object_with_get_own_property" [(F.object_with_primitive_value_2
    (F.object_new_2 F.null_0 sampleClass) (ByteIndex.asString s ok)).val,
    atom "builtin_get_own_prop_string"] = _
  rw [withValue,← ByteIndex.exotic_slot]
  have clean : (rawBox [ByteIndex.slotEntry s]).ok = true :=
    by simp [rawBox,ls,T.ok,sampleClass,units,ByteIndex.slotEntry,pair,atom,present]
  have tag : (atom "builtin_get_own_prop_string").ok = true := by simp [atom,T.ok]
  simp only [op,clean,tag,List.all_cons,List.all_nil]
  rfl

theorem ByteIndex.clean_cell (s : Text) : (ByteIndex.cell s).ok = true := by
  simp [ByteIndex.cell,rawBox,ls,T.ok,sampleClass,units,ByteIndex.slotEntry,methodEntry,pair,atom,present]

def ByteIndex.store (s : Text) :=
  Concrete.store (initial.replaceAt 2 (.z 2)) (loc 65537) (ByteIndex.cell s)

theorem ByteIndex.allocated (s : Text) (ok : Text.Valid s) :
    (F.object_alloc_2 F.state_initial_0 (ByteIndex.boxed s ok)).val =
      pair (loc 65537) (ByteIndex.store s) := by
  change op {} "object_alloc" [initial,(ByteIndex.boxed s ok).val] = _
  rw [ByteIndex.built]
  simp only [op,Total.initial_ok,ByteIndex.clean_cell,List.all_cons,List.all_nil]
  rfl

theorem ByteIndex.stored (s : Text) (ok : Text.Valid s) :
    Has (.pair .t_object_loc .t_state) (pair (loc 65537) (ByteIndex.store s)) := by
  rw [← ByteIndex.allocated s ok]
  exact (F.object_alloc_2 F.state_initial_0 (ByteIndex.boxed s ok)).property

def ByteIndex.state (s : Text) (ok : Text.Valid s) : E .t_state :=
  ⟨ByteIndex.store s,.second (ByteIndex.stored s ok)⟩

theorem ByteIndex.clean (s : Text) : (ByteIndex.store s).ok = true := by
  refine Total.storeOK (Total.setOK 2 Total.initial_ok ?_) ?_ (ByteIndex.clean_cell s) ?_
  · simp [T.ok]
  · simp [loc,T.ok]
  · change 0 < 3
    decide

theorem ByteIndex.bound (s : Text) : getObj (ByteIndex.store s) (loc 65537) = ByteIndex.cell s := by
  change getKey (putKey (initial.atN 0) (loc 65537) (ByteIndex.cell s))
    (loc 65537) (.fault "dangling") = _
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.primitive_slot
#print axioms JsProof.JSCert.Source.ByteIndex.exotic_slot
#print axioms JsProof.JSCert.Source.ByteIndex.built
#print axioms JsProof.JSCert.Source.ByteIndex.clean_cell
#print axioms JsProof.JSCert.Source.ByteIndex.allocated
#print axioms JsProof.JSCert.Source.ByteIndex.stored
#print axioms JsProof.JSCert.Source.ByteIndex.clean
#print axioms JsProof.JSCert.Source.ByteIndex.bound
