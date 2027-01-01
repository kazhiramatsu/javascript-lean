import JSourceIndexHeap
import JPreservationGlobalLayout
import JSiteTyped

/-! Read back the arguments of a successful primitive conversion.
Raw integers, object locations, returned numbers and returned strings
are separated by the checked representation of a clean typed term. -/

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


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t x y z : T} {d : Datum} {v : Objects.Value} {k : String}

private theorem value_ok (v : Objects.Value) : (T.val v).ok = true := by simp [T.ok]

theorem Forced.no_abort (stored : outAt x = present (normalOut s (.val v))) :
    ¬ Bypass x := by
  rintro ⟨o,seen,abrupt⟩
  have same := singleton (T.node.inj (seen.symm.trans stored)).2
  have test : op {} "abort" [o.val] = yes := abrupt
  rw [same] at test
  have good := inputs (show (op {} "abort" [normalOut s (.val v)]).ok = true by
    rw [test]; exact value_ok _)
  rw [compute_eq (v := no) r74 good rfl] at test
  cases test

theorem Forced.not_pointer {p : E .t_object_loc} :
    op {} "value_object" [p.val] ≠ .val (.primitive d) := by
  intro eq
  have good := single_arg (show (op {} "value_object" [p.val]).ok = true by
    rw [eq]; exact value_ok _)
  obtain ⟨i,h⟩ := Stored.typed p.property good
  rw [ptr_node good,h] at eq
  cases eq

theorem Forced.primitive {p : E .t_prim}
    (eq : op {} "value_prim" [p.val] = .val (.primitive d)) :
    p.val = .val (.primitive d) := by
  have good := single_arg (show (op {} "value_prim" [p.val]).ok = true by
    rw [eq]; exact value_ok _)
  obtain ⟨u,same⟩ := Stored.typed p.property good
  rw [same] at eq ⊢
  rwa [compute_eq (v := .val (.primitive u)) r1016 (single_ok (value_ok _)) rfl] at eq

theorem Forced.emit (safe : s.ok = true) (val : x = .val v) :
    op {} "out_ter" [s,op {} "res_normal" [op {} "resvalue_value"
      [op {} "value_prim" [x]]]] = normalOut s (.val v) := by
  rw [val,compute_eq (v := .val v) r1016 (single_ok (value_ok _)) rfl,
    compute_eq (v := .val v) r485 (single_ok (value_ok _)) rfl,
    compute_eq (v := result "normal" (.val v)) r472 (single_ok (value_ok _)) rfl]
  have clean : (result "normal" (.val v)).ok = true := by
    simp [result,Concrete.asVal,atom,emptyLab,T.ok]
  exact compute_eq r379 (both_ok safe clean) rfl

theorem Forced.unpack
    (eq : op {} "out_ter" [s,op {} "res_normal" [op {} "resvalue_value"
      [op {} "value_prim" [x]]]] = normalOut t (.val v))
    (fits : x.ok = true → ∃ a, x = .val a) :
    s = t ∧ x = .val v := by
  have clean := node_inputs eq
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at clean
  obtain ⟨a,ha⟩ := fits (single_arg (single_arg (single_arg clean.2)))
  rw [Forced.emit clean.1 ha] at eq
  obtain ⟨st,r⟩ := pair_args (T.node.inj eq).2
  exact ⟨st,ha.trans (triple (T.node.inj r).2).2.1⟩

theorem Forced.returned
    (eq : op {} "ret" [s,x] = answer t y) : s = t ∧ x = y := by
  have eq' : op {} "ret" [s,x] = answer s x := compute_eq r486 (node_inputs eq) rfl
  exact pair_args (T.node.inj (eq'.symm.trans eq)).2

theorem Forced.attr_not_missing {a : E .t_attributes} :
    op {} "full_descriptor_some" [a.val] ≠ missing := by
  intro eq
  have good := single_arg (show (op {} "full_descriptor_some" [a.val]).ok = true by
    rw [eq]; exact missing_clean)
  obtain ⟨desc,h⟩ := Stored.typed a.property good
  rw [h,compute_eq (v := .attr desc) r287 (single_ok (by simp [T.ok])) rfl] at eq
  cases eq
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Forced.no_abort
#print axioms JsProof.JSCert.Source.Forced.not_pointer
#print axioms JsProof.JSCert.Source.Forced.primitive
#print axioms JsProof.JSCert.Source.Forced.emit
#print axioms JsProof.JSCert.Source.Forced.unpack
#print axioms JsProof.JSCert.Source.Forced.returned
#print axioms JsProof.JSCert.Source.Forced.attr_not_missing
