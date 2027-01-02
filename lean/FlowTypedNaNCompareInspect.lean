import FlowTypedStorageRead
import FlowDataViewEvents
import FlowLinearGuard
import Test262TypedNaNCompareBatch

/-! Each self-inequality assertion goes through a typed exotic
property read. Require a Number and test strict self-equality before
accepting the NaN result. -/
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
open TypedNaNCompare (Tested placed)
open TypedArrayIndex (Snapshot)
open Objects (Heap Calls Value)
open Objects.Assign (indexKey)
open Flow.Linear (require require_iff)
open Flow (Runs)
variable {S : Type} {call : Calls S} {h : Heap S} {fuel : Nat} {w : Witness} {u : Bytes}

def query (call : Calls S) (a : Snapshot) (i fuel : Nat) : Code (Heap S) Number :=
  (TypedStorage.read call a (indexKey i) (.object a.record.id) fuel).bind fun
    | .normal (.primitive (.number x)) => require ((!x.strictEqual x) = true) (.done x)
    | _ => .blocked "Number result required"

theorem query_iff :
    Trace (query call ⟨w,le,s⟩ i fuel) h .nan h ↔
      ∃ x : Number, TypedArrayIndex.fetch call ⟨w,le,s⟩ h (indexKey i) (.object w.id) fuel =
        some (.normal (.primitive (.number x)),h) ∧ x = .nan ∧ (!x.strictEqual x) = true := by
  rw [Trace,Flow.VM.execution_iff,query,Runs.bind_iff]
  constructor
  · rintro ⟨v,next,first,last⟩
    cases v with
    | normal val =>
      cases val with
      | primitive atom =>
        cases atom <;> try cases last
        obtain ⟨ok,output⟩ := require_iff.mp last
        obtain ⟨eq,rfl⟩ := Runs.done_iff.mp output
        exact ⟨_,TypedStorage.read_iff.mp (Flow.VM.execution_iff.mpr first),eq,ok⟩
      | object | symbol => cases last
    | _ => cases last
  · rintro ⟨x,fetch,eq,bad⟩
    exact ⟨.normal (.primitive (.number x)),h,
      Flow.VM.execution_iff.mp (TypedStorage.read_iff.mpr fetch),
      require_iff.mpr ⟨bad,Runs.done_iff.mpr ⟨eq,rfl⟩⟩⟩

def AllNaN (w : Witness) (le : Bool) (s : Bytes) (n : Nat) :=
  w.length = some n ∧
  ∀ i, i < n → ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    Trace (query call ⟨w,le,s⟩ i fuel) h .nan h

theorem allNaN_iff : AllNaN w le s n ↔ Tested w le s n :=
  ⟨fun ⟨len,all⟩ => ⟨len,fun i hi S c h k => query_iff.mp (all i hi S c h k)⟩,
    fun ⟨len,all⟩ => ⟨len,fun i hi S c h k => query_iff.mpr (all i hi S c h k)⟩⟩

open TypedArrayStates (bufferId)

structure Observed (m : Method) (e : Element) (f : Factory) (le : Bool)
    (i : Nat) (s u t : Bytes) : Prop where
  preserved : ∀ j, u bufferId j = s bufferId j
  unaffected : ∀ b, b ≠ bufferId → ∀ j, t b j = u b j
  samples : AllNaN (sample m e f) le t m.width
  controls : AllNaN (placed m e f i) le t 3
  both : ∀ j, j < m.width → j < 3

theorem observed_iff :
    Observed m e f le i s u t ↔ TypedNaNCompare.Compared m e f le i s u t :=
  ⟨fun ok => ⟨ok.preserved,ok.unaffected,allNaN_iff.mp ok.samples,
      allNaN_iff.mp ok.controls,ok.both⟩,
    fun ok => ⟨ok.preserved,ok.unaffected,allNaN_iff.mpr ok.samples,
      allNaN_iff.mpr ok.controls,ok.both⟩⟩

end JsProof.Test262.NaNFlow.Comparison
