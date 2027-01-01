import JSourceReadModern

/-! Connect every receiver and call implementation to the corrected
    read on the domain of the pinned string profile. -/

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

theorem StringGet.read_eq (made : StringExotic.Created p.text)
    (licensed : StringIndex.own p.text (StringGet.table p) (.string word) = none →
      StringExotic.available word = true) :
    StringExotic.read p.after (.string word) =
      StringGet.pick (StringIndex.own p.text (StringGet.table p) (.string word)) := by
  rw [StringExotic.read,StringGet.search made licensed]
  cases StringIndex.own p.text (StringGet.table p) (.string word) with
  | none => rfl
  | some desc => cases desc <;> rfl

theorem StringGet.get_iff (made : StringExotic.Created p.text)
    (licensed : StringIndex.own p.text (StringGet.table p) (.string word) = none →
      StringExotic.available word = true)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value) :
    Get call p.after freshId (.string word) receiver 3 (.normal v,p.after) ↔
      StringExotic.read p.after (.string word) = some v := by
  refine ⟨fun proof => ?_,fun eq => StringExotic.reads eq call receiver⟩
  obtain ⟨x,yields⟩ := (StringGet.table_safe p).primitive made.size word
  have correct : StringExotic.read p.after (.string word) = some (.primitive x) :=
    (StringGet.read_eq made licensed).trans (StringGet.pick_iff.mpr yields)
  have seen := Objects.get_iff.mp (StringExotic.reads correct call receiver)
  have same := Option.some.inj (seen.symm.trans (Objects.get_iff.mp proof))
  exact Objects.Completion.normal.inj (Prod.mk.inj same).1 ▸ correct

theorem StringGet.fidelity (made : StringExotic.Created p.text)
    (heap : StringGet.Heap st l (StringGet.table p) p.text)
    (valid : Text.Valid word)
    (licensed : StringIndex.own p.text (StringGet.table p) (.string word) = none →
      StringExotic.available word = true)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value) :
    StringGet.Observes cfg st cx l word v ↔
      Get call p.after freshId (.string word) receiver 3 (.normal v,p.after) := by
  rw [StringGet.observes heap valid licensed,StringGet.get_iff made licensed,
    StringGet.read_eq made licensed,StringGet.pick_iff]

theorem StringGet.executes (made : StringExotic.Created p.text)
    (heap : StringGet.Heap st l (StringGet.table p) p.text)
    (valid : Text.Valid word)
    (licensed : StringIndex.own p.text (StringGet.table p) (.string word) = none →
      StringExotic.available word = true) :
    StringGet.run heap valid =
      (StringExotic.read p.after (.string word)).map (StringGet.done st) := by
  obtain ⟨_,yields⟩ := heap.safe.primitive heap.layout.bound word
  rw [StringGet.run_eq heap valid licensed yields,StringGet.read_eq made licensed,
      StringGet.pick_iff.mpr yields]
  rfl

/-- Comparing any complete outcome rules out hidden abrupt exits
    and state changes on either side. -/
theorem StringGet.all_results (made : StringExotic.Created p.text)
    (heap : StringGet.Heap st l (StringGet.table p) p.text)
    (valid : Text.Valid word)
    (licensed : StringIndex.own p.text (StringGet.table p) (.string word) = none →
      StringExotic.available word = true)
    (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ x, (∀ call : Calls BoxedBrand.State, ∀ receiver : Objects.Value, ∀ outcome,
      Get call p.after freshId (.string word) receiver 3 outcome ↔
      outcome = (.normal (.primitive x),p.after)) ∧
    ∀ result, StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) result) ↔
      result.val = normalOut st.val (.val (.primitive x)) := by
  obtain ⟨x,yields⟩ := heap.safe.primitive heap.layout.bound word
  refine ⟨x,?_,fun _ => StringGet.iff heap valid rfl licensed yields⟩
  intro call receiver outcome
  have read : Get call p.after freshId (.string word) receiver 3 (.normal (.primitive x),p.after) :=
    (StringGet.get_iff made licensed call receiver).mpr
      ((StringGet.read_eq made licensed).trans (StringGet.pick_iff.mpr yields))
  exact ⟨fun got => Option.some.inj ((Objects.get_iff.mp got).symm.trans
    (Objects.get_iff.mp read)),fun eq => eq.symm ▸ read⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.read_eq
#print axioms JsProof.JSCert.Source.StringGet.get_iff
#print axioms JsProof.JSCert.Source.StringGet.fidelity
#print axioms JsProof.JSCert.Source.StringGet.executes
#print axioms JsProof.JSCert.Source.StringGet.all_results
