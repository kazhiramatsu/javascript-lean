import JSourceGetOnlyEdit
import JSourceGetOnlyReceipt
import JSourceGetTests

/-! Synthetic reads, mutations and a rejection of a wrong code unit.
    The negative test uses the embedded call itself as its premise. -/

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

theorem UniqueGet.copy_digits (big : Bool) (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ valid : Text.Valid [50,52], UniqueGet.Boxed cfg cx valid [50,52] := by
  obtain ⟨valid,reads⟩ := DataGet.copy_digits big cfg cx
  exact ⟨valid,UniqueGet.boxed (by decide) reads⟩

theorem UniqueGet.surrogates (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ valid : Text.Valid [55357,56832], UniqueGet.Boxed cfg cx valid [55357,56832] := by
  obtain ⟨valid,reads⟩ := DataGet.surrogates cfg cx
  exact ⟨valid,UniqueGet.boxed (by decide) reads⟩

theorem UniqueGet.only_unit {u : Nat} {other : Objects.Value} {result : E .t_out}
    {state : T}
    (exactRead : UniqueGet.Exact cfg st cx l word (some (StringIndex.data u))
      (.primitive (.text [u])))
    (name : key.val = units word)
    (run : Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) result))
    (answer : result.val = normalOut state (.val other)) :
    state = st.val ∧ other = .primitive (.text [u]) := by
  have same := answer.symm.trans ((exactRead.iff name).mp run)
  have part := pair_args (T.node.inj same).2
  exact ⟨part.1,T.val.inj (congrArg (fun x => x.atN 1) part.2)⟩

theorem UniqueGet.wrong_surrogate (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ valid : Text.Valid [55357,56832],
    let state := StringBox.final valid
    let pointer := StringBox.pointer valid
    let key := HeapReplay.key (NumberInput.valid 1)
    UniqueGet.Boxed cfg cx valid [55357,56832] ∧
    ∀ result, Execution.Derives cfg (.expr state cx (F.spec_object_get_2 pointer key) result) →
      result.val ≠ normalOut state.val (units [55357]) := by
  obtain ⟨valid,proof⟩ := UniqueGet.surrogates cfg cx
  refine ⟨valid,proof,?_⟩
  intro result run wrong
  have same := UniqueGet.only_unit (other:=.primitive (.text [55357]))
    (proof.2 1 (by decide)) rfl run wrong
  cases same.2

theorem UniqueGet.nonnull_gap (good : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (cfg : Input) (cx : E .t_execution_ctx) (out : E .t_out) :
    ¬ Execution.Derives cfg (.expr (StringBox.final good) cx
      (F.spec_object_get_2 (StringBox.pointer good)
        (HeapReplay.key (NumberInput.valid 2147483648))) out) := by
  apply UniqueGet.blocked (StringBox.layout good size) rfl
  change (if Assign.indexKey 2147483648 = Assign.lengthKey then some (StringBox.length str) else none) = none
  exact ite_eq_right (Arrays.indexKey_not_length (by decide))

theorem UniqueGet.assign_then_read (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) mode
      (script mode (ByteIndex.box ++
        "\nv['2']='Z';assert.sameValue(v[2],'Z');assert.sameValue(v[11],undefined);")) ts ∧
      StringExotic.parse ts = some p ∧ StringExotic.operands p = [] ∧
      StringReplay.Ran false p ∧ UniqueGet.Sequence cfg cx p :=
  (UniqueGet.replay cfg cx).mp (StringReplay.shadow mode)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.copy_digits
#print axioms JsProof.JSCert.Source.UniqueGet.surrogates
#print axioms JsProof.JSCert.Source.UniqueGet.only_unit
#print axioms JsProof.JSCert.Source.UniqueGet.wrong_surrogate
#print axioms JsProof.JSCert.Source.UniqueGet.nonnull_gap
#print axioms JsProof.JSCert.Source.UniqueGet.assign_then_read
