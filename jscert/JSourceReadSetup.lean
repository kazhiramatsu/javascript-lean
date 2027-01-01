import JSourceReadAgree

/-! Recover the allocation and assignment checks from the observed setup.
    An existing own key is necessarily read-only at allocation. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {p : Setup} {a : Assertion} {x : Datum} {program : Program} {helpers : Bool}

theorem StringGet.intact (made : StringExotic.Created str) {desc : Descriptor}
    (hit : (Receiver.string str).node.own (.string word) = some desc) :
    desc = StringBox.length str ∨ ∃ u, desc = StringIndex.data u := by
  rw [made.exotic,StringIndex.own] at hit
  change (match (if Key.string word = Assign.lengthKey then some (StringBox.length str) else none) with
    | some d => some d
    | none => StringIndex.property str (.string word)) = some desc at hit
  by_cases eq : Key.string word = Assign.lengthKey
  · rw [ite_eq_left eq] at hit
    exact .inl (Option.some.inj hit).symm
  · rw [ite_eq_right eq] at hit
    obtain ⟨u,_,rfl⟩ := StringIndex.code_unit made.valid made.size
      (show StringIndex.property str (.string word) = some desc from hit)
    exact .inr ⟨u,rfl⟩

theorem StringGet.absence (made : StringExotic.Created str)
    (fresh : DescriptorScripts.freshField word = true) {post : World}
    (stored : ∀ call : Calls BoxedBrand.State,
      Objects.Set call (StringExotic.heap str) freshId (.string word)
        (.primitive x) (.object freshId) 3 (.normal true,post)) :
    (Receiver.string str).node.own (.string word) = none ∧
    Objects.search (StringExotic.heap str) freshId (.string word) 3 = some none := by
  let q : Setup := ⟨true,str,none⟩
  have licensed : StringExotic.available word = true := by
    simp [StringExotic.available,fresh]
  have scan := StringGet.search (p := q) (word := word) made (fun _ => licensed)
  rw [← StringGet.modern made] at scan
  change Objects.search (StringExotic.heap str) freshId (.string word) 3 =
    some (((Receiver.string str).node.own (.string word)).map (fun d => ⟨freshId,d⟩)) at scan
  cases h : (Receiver.string str).node.own (.string word) with
  | none => rw [h] at scan; exact ⟨rfl,scan⟩
  | some desc =>
    have success := Objects.set_iff.mp (stored (fun _ _ _ world => (.normal .undef,world)))
    rw [Objects.set,scan,h] at success
    rcases StringGet.intact made h with rfl | ⟨u,rfl⟩ <;> cases success

theorem StringGet.ready_iff :
    p.ready = true ↔ StringExotic.Created p.text ∧ p.Stored := by
  refine ⟨StringExotic.stored,?_⟩
  rintro ⟨made,stored⟩
  rw [Setup.ready,Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · change decide (p.text.length ≤ 4294967295 ∧ p.text.all (fun u => u < 65536)) = true
    exact decide_eq_true ⟨made.size,(StringReplay.valid_iff _).mpr made.valid⟩
  rw [Setup.Stored] at stored
  cases w : p.write with
  | none => rfl
  | some pair =>
    obtain ⟨k,v⟩ := pair
    rw [w] at stored
    obtain ⟨obj,fresh,written,_⟩ := stored
    obtain ⟨own,chain⟩ := StringGet.absence made fresh written
    simp only [obj,fresh,own,chain,decide_true,Bool.and_self]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.intact
#print axioms JsProof.JSCert.Source.StringGet.absence
#print axioms JsProof.JSCert.Source.StringGet.ready_iff
