import JSourceBlockedIff

/-! The original and repaired judgments on the *same* allocated state,
and a comparison with the actual pinned StringExotic heap search.
Both absence of a derivation and derivation of absence are tested. -/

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

theorem Forced.sample_state : sampleHeap.val = ByteIndex.store [97,98] := by
  change sampleState = _
  rw [sampleState,sampleObject]
  rfl

theorem Forced.sample (cfg : Input) (cx : E .t_execution_ctx) (out : Getter) :
    ¬ Execution.Derives cfg
      (.spec sampleHeap cx (F.spec_object_get_own_prop_2 sampleLocation boundaryKey) out) := by
  intro run
  have box : Forced.Record sampleHeap.val sampleLocation.val [97,98] decimalUnits := by
    rw [Forced.sample_state]
    exact Forced.record _ _
  have head : (F.spec_object_get_own_prop_2 sampleLocation boundaryKey).val =
      .node "spec_object_get_own_prop" [sampleLocation.val,units decimalUnits] :=
    node_eq r832 (both_ok box.valid (text_clean _))
  obtain ⟨d,found,_⟩ := Forced.classify box run head
  rw [(IndexReport.excluded _ _).mpr rfl] at found
  contradiction

theorem Forced.separation (cfg : Input) (cx : E .t_execution_ctx) :
    Typed.Derives cfg (.spec sampleHeap cx (F.spec_object_get_own_prop_2 sampleLocation boundaryKey)
      (F.ret_2 sampleHeap wrongCharacter)) ∧
    (F.ret_2 sampleHeap wrongCharacter).val =
      .node "specret_val" [sampleHeap.val,.attr (StringIndex.data 97)] ∧
    ByteIndex.source [97,98] (-2147483648) =
      some (.data (.primitive (.text [])) false true false) ∧
    StringIndex.property [97,98] (.string decimalUnits) = none ∧
    JsProof.Test262.StringExotic.read (heap [97,98]) (.string decimalUnits) =
      some (.primitive .undef) ∧
    (∀ out : Getter, ¬ Execution.Derives cfg
      (.spec sampleHeap cx (F.spec_object_get_own_prop_2 sampleLocation boundaryKey) out)) := by
  have prior := referenceCounterexample cfg cx
  let p : Setup := ⟨true,[97,98],none⟩
  have made : Created p.text := created (by decide)
  have got := ByteIndex.read (p := p) (i := 2147483648) made
    (by decide) (by intro _ _ impossible; contradiction)
  rw [ByteIndex.element,dite_eq_right (by decide)] at got
  exact ⟨prior.1,prior.2.1,ByteIndex.sample.1,prior.2.2.1,got,Forced.sample cfg cx⟩

/-- For any strictly larger present index the corrected *current*
execution relation actually has a determinate missing answer.
The Test262 read must nevertheless return a character. -/
theorem Forced.missed (cfg : Input) (cx : E .t_execution_ctx)
    {p : Setup} {i : Nat} (made : Created p.text) (hit : i < p.text.length)
    (large : 2147483648 < i) (apart : ByteIndex.Unwritten p i) :
    IndexReport.Missed p i p.text[i] ∧
    (∃ out, Execution.Derives cfg (Forced.ask p.text (ByteIndex.digits i) made.valid
        (NumberInput.valid _) cx out) ∧ out.val = getter (ByteIndex.store p.text)) ∧
    (∀ out, Execution.Derives cfg (Forced.ask p.text (ByteIndex.digits i) made.valid
        (NumberInput.valid _) cx out) → out.val = getter (ByteIndex.store p.text)) ∧
    ¬ (∃ out, Execution.Derives cfg (Forced.ask p.text (ByteIndex.digits i) made.valid
        (NumberInput.valid _) cx out) ∧
      out.val = answer (ByteIndex.store p.text) (.attr (StringIndex.data p.text[i]))) := by
  have result := IndexReport.beyond p.text large
  have exactAt := Forced.exact made.valid (NumberInput.valid i) cfg cx
  refine ⟨IndexReport.missed made hit large apart,(exactAt none).mpr result,?_,?_⟩
  · intro out run
    obtain ⟨d,chosen,eq⟩ := (Forced.iff made.valid (NumberInput.valid _) cfg cx _).mp run
    cases Option.some.inj (result.symm.trans chosen)
    exact eq
  · intro e
    have present := (exactAt (some (StringIndex.data p.text[i]))).mp e
    cases Option.some.inj (result.symm.trans present)

theorem Forced.end_of_string (cfg : Input) (cx : E .t_execution_ctx)
    {p : Setup} {i : Nat} (made : Created p.text) (small : i < Arrays.maxLength)
    (large : 2147483648 < i) (outside : p.text.length ≤ i)
    (apart : ByteIndex.Unwritten p i) :
    JsProof.Test262.StringExotic.read p.after (Assign.indexKey i) = some (.primitive .undef) ∧
    (∃ out, Execution.Derives cfg (Forced.ask p.text (ByteIndex.digits i) made.valid
      (NumberInput.valid _) cx out) ∧ out.val = getter (ByteIndex.store p.text)) :=
  ⟨(IndexReport.long made small large apart).2.2.mpr outside,
    (Forced.exact made.valid (NumberInput.valid i) cfg cx none).mpr (IndexReport.beyond _ large)⟩
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Forced.sample_state
#print axioms JsProof.JSCert.Source.Forced.sample
#print axioms JsProof.JSCert.Source.Forced.separation
#print axioms JsProof.JSCert.Source.Forced.missed
#print axioms JsProof.JSCert.Source.Forced.end_of_string
