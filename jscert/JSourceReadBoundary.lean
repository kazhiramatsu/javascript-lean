import JSourceReadScript
import JSourceReplayTests

/-! Use an ordinary JavaScript source with a short string and the
    problematic decimal spelling. The inherited path returns undefined
    under the repair, but the prior execution admits no result. -/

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
variable {p : Setup} {a : Assertion} {x : Datum} {program : StringExotic.Program} {helpers : Bool}

def StringGet.edgeText := "\nassert.sameValue(v['2147483648'],undefined);"
def StringGet.edge : StringExotic.Program :=
  ⟨⟨true,[97,98],none⟩,[.same (.literal (.text Restore.decimalUnits)) .undef]⟩

theorem StringGet.edge_parse : StringGet.parseCut ByteIndex.box StringGet.edgeText =
    some StringGet.edge := by rfl'

theorem StringGet.edge_verdict :
    ByteIndex.checkCut false [] ByteIndex.box StringGet.edgeText = some true ∧
    StringReplay.gate StringGet.edge = false := by decide +kernel

theorem StringGet.edge_replay (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let raw := script mode (ByteIndex.box ++ StringGet.edgeText)
    StringExotic.Pass false [] mode raw ∧ StringGet.Pass cfg cx false [] mode raw ∧
    StringGet.Verified cfg cx false StringGet.edge := by
  have proof := StringGet.from_cut cfg cx StringGet.edge_verdict.1 mode
  exact ⟨(StringGet.pass_iff cfg cx).mp proof,proof,
    (StringGet.parsed_iff cfg cx StringGet.edge_parse rfl).mp StringGet.edge_verdict.1⟩

theorem StringGet.edge_result (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ st l, StringGet.Frame cfg cx StringGet.edge.setup st l ∧
    let q := F.spec_object_get_2 l (HeapReplay.key (NumberInput.valid 2147483648))
    (∀ out, ¬ Execution.Derives cfg (.expr st cx q out)) ∧
    (∀ out, StringGet.Call cfg (.expr st cx q out) ↔ out.val = normalOut st.val (.val .undef)) ∧
    (∀ call : Calls BoxedBrand.State, ∀ receiver outcome,
      Get call StringGet.edge.setup.after freshId (Assign.indexKey 2147483648) receiver 3 outcome ↔
        outcome = (.normal .undef,StringGet.edge.setup.after)) := by
  obtain ⟨st,l,f,each⟩ := StringGet.at_index (StringGet.edge_replay cfg cx false).2.2
  obtain ⟨k,valid,d,x,cert⟩ := each 0 (.same (.literal (.text Restore.decimalUnits)) .undef) rfl
  have keyEq : k = ByteIndex.digits 2147483648 := Option.some.inj (cert.key.symm.trans (by rfl'))
  have valueEq : x = .undef := Option.some.inj cert.value.symm
  subst k x
  refine ⟨st,l,f,fun out => UniqueGet.blocked f.heap.layout rfl ?_,cert.returned,cert.modern⟩
  change (if Assign.indexKey 2147483648 = Assign.lengthKey then some (StringBox.length [97,98])
    else none) = none
  exact ite_eq_right (Arrays.indexKey_not_length (by decide))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.edge_parse
#print axioms JsProof.JSCert.Source.StringGet.edge_verdict
#print axioms JsProof.JSCert.Source.StringGet.edge_replay
#print axioms JsProof.JSCert.Source.StringGet.edge_result
