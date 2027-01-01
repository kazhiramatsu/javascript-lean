import JSourceGetReceipt
import JSourceReplayTests
import JSourceCopyTests

/-! Controls for concrete output, string writes and missing properties. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Objects Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}

open JsProof.Test262

theorem DataGet.result_only (ready : st.val.ok = true)
    {other : Objects.Value} {state : T}
    (same : (DataGet.result st v w e f).val = normalOut state (.val other)) :
    st.val = state ∧ v = other := by
  rw [DataGet.normal ready] at same
  have part := pair_args (T.node.inj same).2
  exact ⟨part.1,T.val.inj (congrArg (fun x => x.atN 1) part.2)⟩

theorem DataGet.false_value (ready : st.val.ok = true) (u : Nat) :
    (DataGet.result st (.primitive (.text [u])) false true false).val ≠
      normalOut st.val Concrete.undef := by
  intro same
  have bad := DataGet.result_only (other:=.primitive .undef) ready same
  cases bad.2

theorem DataGet.copy_digits (big : Bool) (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ valid : Text.Valid [50,52], DataGet.Boxed cfg cx valid [50,52] := by
  obtain ⟨_,_,_,_,_,receipt⟩ := StringCopy.example_receipt big cfg cx
  exact ⟨_,DataGet.receipt receipt⟩

theorem DataGet.surrogates (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ valid : Text.Valid [55357,56832], DataGet.Boxed cfg cx valid [55357,56832] := by
  obtain ⟨_,_,_,bridge,_⟩ := StringBox.code_units cfg cx TypedSetPrimitive.initial
  refine ⟨(StringBox.domain bridge.box).valid,?_,?_⟩
  · exact DataGet.from_common _ StringBox.name_valid (w:=false) (e:=false) (f:=false)
      bridge.length
  intro j hit
  have small : j < 2147483648 := Nat.lt_of_lt_of_le hit (by decide)
  exact DataGet.from_common _ (NumberInput.valid j) (w:=false) (e:=true) (f:=false)
    ((bridge.characters j hit).mpr small)

theorem DataGet.assign_then_read (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) mode
      (script mode (ByteIndex.box ++
        "\nv['2']='Z';assert.sameValue(v[2],'Z');assert.sameValue(v[11],undefined);")) ts ∧
      StringExotic.parse ts = some p ∧ StringExotic.operands p = [] ∧
      StringReplay.Ran false p ∧ DataGet.Sequence cfg cx p :=
  (DataGet.replay cfg cx).mp (StringReplay.shadow mode)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.DataGet.result_only
#print axioms JsProof.JSCert.Source.DataGet.false_value
#print axioms JsProof.JSCert.Source.DataGet.copy_digits
#print axioms JsProof.JSCert.Source.DataGet.surrogates
#print axioms JsProof.JSCert.Source.DataGet.assign_then_read
