import JSourceBlockedSelect
import JSourceBlockedOutput

/-! Invert both conversion subderivations. A normal result is forced.
Object conversion cannot start from a primitive input, even when a
different typed witness for the same raw command is chosen. -/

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

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

variable {i : Int} {n : Number} {o : E .t_out} {e : E .t_ext_expr}

theorem Forced.outputNumber {u : E .t_number} {t : T}
    (eq : (F.out_ter_2 st u).val = normalOut t (num n)) :
    st.val = t ∧ u.val = num n := by
  have clean := single_arg (k := "prim_number") (v := u.val)
  have fits : (op {} "prim_number" [u.val]).ok = true →
      ∃ a, op {} "prim_number" [u.val] = .val a := by
    intro h
    obtain ⟨m,same⟩ := Stored.typed u.property (clean h)
    rw [same]
    exact ⟨.primitive (.number m), compute_eq r439 (single_ok (by simp [num,T.ok])) rfl⟩
  obtain ⟨state,raw⟩ := Forced.unpack (x := op {} "prim_number" [u.val]) eq fits
  have good := clean (by rw [raw]; simp [T.ok])
  obtain ⟨m,same⟩ := Stored.typed u.property good
  rw [same,compute_eq (v := num m) r439 (single_ok (by simp [num,T.ok])) rfl] at raw
  exact ⟨state,same.trans raw⟩

theorem Forced.outputString {u : E .t_string} {t : T}
    (eq : (F.out_ter_2 st u).val = normalOut t (units word)) :
    st.val = t ∧ u.val = units word := by
  have clean := single_arg (k := "prim_string") (v := u.val)
  have fits : (op {} "prim_string" [u.val]).ok = true →
      ∃ a, op {} "prim_string" [u.val] = .val a := by
    intro h
    obtain ⟨m,same⟩ := Stored.typed u.property (clean h)
    rw [same]
    exact ⟨.primitive (.text m), compute_eq r440 (single_ok (text_clean _)) rfl⟩
  obtain ⟨state,raw⟩ := Forced.unpack (x := op {} "prim_string" [u.val]) eq fits
  have good := clean (by rw [raw]; simp [T.ok])
  obtain ⟨m,same⟩ := Stored.typed u.property good
  rw [same,compute_eq (v := units m) r440 (single_ok (text_clean _)) rfl] at raw
  exact ⟨state,same.trans raw⟩

theorem Forced.to_number (safe : st.val.ok = true)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_to_number" [units word]) :
    o.val = normalOut st.val (num (fromText word)) := by
  cases at_spec_to_number run code (quiet rfl) with
  | red_spec_to_number_object _ _ ptr _ _ _ _ =>
    exact False.elim (Forced.not_pointer (p := ptr) (d := .text word)
      (singleton (unwrap r891 code).2))
  | red_spec_to_number_prim _ _ p u val =>
    have raw := Forced.primitive (p := p) (d := .text word) (singleton (unwrap r891 code).2)
    have value : u.val = num (fromText word) := by
      rw [val]
      change op {} "convert_prim_to_number" [p.val] = _
      rw [raw]
      exact compute_eq r152 (single_ok (text_clean _)) rfl
    refine Forced.emit (x := (F.prim_number_1 u).val) safe ?_
    change op {} "prim_number" [u.val] = _
    rw [value]
    exact compute_eq r439 (single_ok (by simp [num,T.ok])) rfl

theorem Forced.to_string (safe : st.val.ok = true)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_to_string" [num n])
    (written : text (numberString n) = units word) :
    o.val = normalOut st.val (units word) := by
  cases at_spec_to_string run code (quiet rfl) with
  | red_spec_to_string_object _ _ ptr _ _ _ _ =>
    exact False.elim (Forced.not_pointer (p := ptr) (d := .number n)
      (singleton (unwrap r898 code).2))
  | red_spec_to_string_prim _ _ p u val =>
    have raw := Forced.primitive (p := p) (d := .number n) (singleton (unwrap r898 code).2)
    have value : u.val = units word := by
      rw [val]
      change op {} "convert_prim_to_string" [p.val] = _
      rw [raw]
      exact (compute_eq (v := text (numberString n)) r153 (single_ok (by simp [T.ok])) rfl).trans written
    refine Forced.emit (x := (F.prim_string_1 u).val) safe ?_
    change op {} "prim_string" [u.val] = _
    rw [value]
    exact compute_eq r440 (single_ok (text_clean _)) rfl
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Forced.outputNumber
#print axioms JsProof.JSCert.Source.Forced.outputString
#print axioms JsProof.JSCert.Source.Forced.to_number
#print axioms JsProof.JSCert.Source.Forced.to_string
