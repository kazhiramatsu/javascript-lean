import FlowTypedSetTablesNumeric
import FlowTypedCallbackInit
import Test262TypedSetTablesRun

/-! Exhaustive choice between equal-kind bit transfer and numeric
conversion. The computational fill matches a relational update at
every byte. With no writes even the byte function itself is unchanged. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTablesComposition
open TypedSetTables
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open ByteConversions (Column atIndex)
variable {h t : Bytes} {a b : Witness} {i j n m : Nat} {v : V} {le : Bool}
  {xs ys : Column}
open TypedSetCopyComposition (Bits bits_iff)
open TypedFill (fill filled filled_image canonical Same)

def Written (b : Witness) (le : Bool) (i : Nat) (ys : Column) (h t : Bytes) :=
  ∃ k, Trace (fill b le i ys) h () k ∧ Same k t ∧ (ys = [] → t = k)

theorem written_iff : Written b le i ys h t ↔ TypedArrayIndex.Filled b le i ys h t := by
  constructor
  · rintro ⟨_,ran,same,empty⟩
    exact filled_image (filled ran) same empty
  · intro ok
    obtain ⟨u,ran,same⟩ := canonical ok
    refine ⟨u,ran,same,?_⟩
    intro eq; subst ys
    cases ok
    cases Flow.VM.execution_iff.mp ran
    rfl

def Moved (a b : Witness) (le : Bool) (v : V) (i : Nat) (xs ys : Column)
    (h t : Bytes) :=
  if a.view.element = b.view.element then Bits a b v i ys.length xs.length h t
  else Flow.TypedTransfer.Execution (port a b le) (remote a b v) (ops a b le)
      ⟨[],h⟩ .start ⟨.result,.normal,⟨[],t⟩⟩ ∧
    Written b le i ys h t

theorem moved_iff : Moved a b le v i xs ys h t ↔ Transferred a b le v i xs ys h t := by
  rw [Moved]
  constructor
  · by_cases same : a.view.element = b.view.element
    · rw [ite_eq_left same]
      exact fun ran => .bits (bits_iff.mp ran)
    · rw [ite_eq_right same,Flow.TypedTransfer.execution_iff (models a b le),written_iff]
      exact fun ran => .numeric same ran.1 ran.2
  · intro ran
    cases ran with
    | bits ok =>
      rw [ite_eq_left ok.exact.same]
      exact bits_iff.mpr ok
    | numeric different copy writes =>
      rw [ite_eq_right different,Flow.TypedTransfer.execution_iff (models a b le),written_iff]
      exact ⟨copy,writes⟩

end JsProof.Test262.TypedSetTablesComposition
