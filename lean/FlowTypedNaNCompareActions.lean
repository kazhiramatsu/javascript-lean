import FlowTypedCallbackWriteIndexed
import FlowTypedCallbackWriteDefine
import FlowTypedRangeHooks
import FlowTypedRangeLookup
import Test262TypedNaNCompareEffects

/-! Exercise each of the three actual write paths. An assignment to
the receiver itself does not call an ordinary setter. A descriptor
write additionally validates the descriptor and checks the result
of DefinePropertyOrThrow. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow.Comparison
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : Objects.DataViews.History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNCompare (Method control sample)
open TypedStaticStore (record layout)
open Objects.DataViews (Update)
open Objects.DataViews.Overlay (applyTo)
variable {m : Method} {c d : Objects.DataViews.History}
open TypedNaNCompare (Action Fill SetZero DefineZero descriptor)
open TypedRangeComposition (normal normal_iff Linked linked_iff)
open TypedWriteComposition (indexed indexed_iff define define_iff)
open TypedArrayWrite (Primitive fromView fromHeap)
open Objects (Heap)
open Objects.Assign (indexKey)
open GeneratorMeta (key)

def Written (a : Witness) (le : Bool) (s t : Bytes) :=
  let live := TypedArrayIndex.Snapshot.mk a le s
  ∀ (S : Type) (hook : Primitive S) (h : Heap S),
    Trace (indexed hook (fromView live) (indexKey 0) (.primitive nan))
      (fromHeap live h) (.normal true) (fromHeap ⟨a,le,t⟩ h)

theorem written_iff : Written a le s t ↔ SetZero a le s t :=
  ⟨fun ok S hook call h => indexed_iff.mp (ok S hook h) call,
    fun ok S hook h => indexed_iff.mpr fun call => ok S hook call h⟩

def Defined (a : Witness) (le : Bool) (s t : Bytes) :=
  let live := TypedArrayIndex.Snapshot.mk a le s
  descriptor.valid = true ∧
  TypedArrayWrite.orThrow a.id (.normal true) = .normal (.object a.id) ∧
  ∀ (S : Type) (hook : Primitive S) (h : Heap S),
    Trace (define hook (fromView live) (key "0") descriptor)
      (fromHeap live h) (.normal true) (fromHeap ⟨a,le,t⟩ h)

theorem defined_iff : Defined a le s t ↔ DefineZero a le s t :=
  ⟨fun ⟨v,o,ok⟩ => ⟨v,o,fun S hook h => define_iff.mp (ok S hook h)⟩,
    fun ⟨v,o,ok⟩ => ⟨v,o,fun S hook h => define_iff.mpr (ok S hook h)⟩⟩

def Filled (e : Element) (f : Factory) :=
  let w := record 3 e f
  Linked "fill" TypedRange.filler (layout 3 e f) w.capacity ∧
    Trace (normal .numeric w.length (.fill (.primitive nan) .undef .undef))
      TypedRange.start (.normal (.fill nan 0 3)) TypedRange.start

theorem filled_iff : Filled e f ↔ Fill e f := and_congr linked_iff normal_iff

def Applied (m : Method) (e : Element) (f : Factory) (le : Bool)
    (log : Objects.DataViews.History) : Prop :=
  match m with
  | .fill => Filled e f
  | .assign => ∀ s, Written (record 1 e f) le s (applyTo s Update.word log)
  | .define => ∀ s, Defined (record 1 e f) le s (applyTo s Update.word log)

theorem applied_iff : Applied m e f le log ↔ Action m e f le log := by
  cases m with
  | fill => exact filled_iff
  | assign => exact forall_congr' fun _ => written_iff
  | define => exact forall_congr' fun _ => defined_iff

end JsProof.Test262.NaNFlow.Comparison
