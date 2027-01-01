import JRestoreStringWindow

/-! Compute exactly the terminal predicates and descriptor wrappers of
JsPrettyRules.v:5104–5111 under the string-window invariant. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects

def characterDescriptor (v : E .t_string) :=
  F.full_descriptor_some_1 (F.attributes_data_intro_4 v F.false_0 F.true_0 F.false_0)

def characterAt (s : E .t_string) (i : E .t_int) :=
  characterDescriptor (F.string_sub_3 s i F.sym45)

def readDescriptor : Option Descriptor → T
  | none => atom "full_descriptor_undef"
  | some d => .attr d

theorem boundsLe {l k : E .t_int} {n i : Int} (len : l.val = .z n) (idx : k.val = .z i) :
    holds (F.sym49 l k) ↔ n ≤ i := by
  change op {} "<=" [l.val,k.val] = yes ↔ _
  rw [len,idx]
  have b : op {} "<=" [.z n,.z i] = flag (n ≤ i) := by
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [b]
  simp [yes,flag]

theorem boundsGt {l k : E .t_int} {n i : Int} (len : l.val = .z n) (idx : k.val = .z i) :
    holds (F.sym50 l k) ↔ i < n := by
  change op {} ">" [l.val,k.val] = yes ↔ _
  rw [len,idx]
  have b : op {} ">" [.z n,.z i] = flag (i < n) := by
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [b]
  simp [yes,flag]

theorem characterResult {v : E .t_string} {u : List Nat} (h : v.val = units u) :
    (characterDescriptor v).val = .attr (.data (.primitive (.text u)) false true false) := by
  have t : (F.value_prim_1 (F.prim_string_1 v)).val = units u := by
    change op {} "value_prim" [op {} "prim_string" [v.val]] = _
    have p : Payload (units u) := payload_literal (.text u)
    rw [h,p.prim_string,p.value_prim]
  have a : (F.attributes_data_intro_4 v F.false_0 F.true_0 F.false_0).val =
      .attr (.data (.primitive (.text u)) false true false) := by
    change op {} "attributes_data_intro" [(F.value_prim_1 (F.prim_string_1 v)).val,no,yes,no] = _
    rw [t]
    simp only [op,units,no,yes,flag,T.ok,List.all_cons,List.all_nil]
    rfl
  change op {} "full_descriptor_some"
    [op {} "attributes_data_of" [(F.attributes_data_intro_4 v F.false_0 F.true_0 F.false_0).val]] = _
  rw [a]
  have p : Payload (.attr (.data (.primitive (.text u)) false true false)) :=
    ⟨by simp [T.ok], (by decide : "" ≠ "res"), fun _ => nofun⟩
  rw [p.attributes_data_of,p.full_descriptor_some]

theorem characterWithin {s : E .t_string} {k : E .t_int} {u : List Nat} {i : Nat}
    (str : s.val = units u) (idx : k.val = .z i) (within : i < u.length) :
    (characterAt s k).val = .attr (StringIndex.data u[i]) := by
  apply characterResult (u := [u[i]])
  change op {} "string_sub" [s.val,k.val,.z 1] = _
  rw [str,idx,rawUnit _ _ _ within]

theorem stringLength {s : E .t_string} {u : List Nat} (str : s.val = units u) :
    (F.String_length_1 s).val = .z u.length := by
  change op {} "String.length" [s.val] = _
  rw [str]
  simp only [op,units,T.ok,List.all_cons,List.all_nil]
  rfl

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.boundsLe
#print axioms JsProof.JSCert.Restore.boundsGt
#print axioms JsProof.JSCert.Restore.characterResult
#print axioms JsProof.JSCert.Restore.characterWithin
#print axioms JsProof.JSCert.Restore.stringLength
