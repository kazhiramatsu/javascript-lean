import FlowTypedSetSameResizeRound

/-! The mismatch path checks length before the first element. Require
the actual BigInt read against the expected Number for every ordinary
hook and fuel, and rule out success under the same allocation choice. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResizeComposition
open TypedSetSameResize
open Objects.TypedArrays (Witness Element)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Flow.Linear (Code require)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (required followed)
open Values (Datum)
variable {p : TypedSetSameResize.Program} {w : Witness} {i n m : Nat} {e : Element}
  {b c : Block} {h t : Bytes} {x : Datum} {xs : Column} {le success diagnostic : Bool}

def Zero (e : Element) (le : Bool) (b : Block) (xs : Column) :=
  ∃ (z : Int) (n : Values.Number),
    Trace (expect (atIndex xs 0 = some (.number n))) () () () ∧
    Trace (expect (Datum.big z ≠ .number n)) () () () ∧
    ∀ (S : Type) (call : Objects.Calls S) (heap : Objects.Heap S) (fuel : Nat),
      TypedStorage.Read call ⟨target e b,le,b.data⟩ heap (Objects.Assign.indexKey 0)
        (.object (target e b).id) fuel (.normal (.primitive (.big z))) heap

def Rejected (e : Element) (le : Bool) (b : Block) (xs : Column) :=
  Trace (expect ((target e b).length = some xs.length)) () () () ∧ Zero e le b xs ∧
  ¬ CheckedView e le b xs

theorem rejected_iff : Rejected e le b xs ↔ FirstFailure e le b xs := by
  rw [Rejected,expect_iff,checked_view]
  constructor
  · rintro ⟨size,⟨z,n,index,ne,read⟩,no⟩
    exact ⟨size,⟨z,n,expect_iff.mp index,expect_iff.mp ne,fun S call heap fuel =>
      TypedStorage.read_iff.mp (read S call heap fuel)⟩,no⟩
  · intro a
    obtain ⟨z,n,index,ne,read⟩ := a.atZero
    exact ⟨a.size,⟨z,n,expect_iff.mpr index,expect_iff.mpr ne,fun S call heap fuel =>
      TypedStorage.read_iff.mpr (read S call heap fuel)⟩,a.unequal⟩

def Finish (p : TypedSetSameResize.Program) (e : Element) (le : Bool) (b : Block) (grow : Bool) :=
  ∃ c, Repeated e le p.maximum b p.initial p.first.count grow c ∧
    CheckedView e le (result e c) (expected p.fallback p.first grow) ∧
    ∀ shrink, ∃ d, Repeated e le p.maximum (result e c)
      (resized e p.initial p.first.count grow) p.last.count shrink d ∧
      CheckedView e le (result e d) (expected (expected p.fallback p.first grow) p.last shrink)

theorem finish_iff : Finish p e le b success ↔ Passes p e le b success :=
  exists_congr fun _ => and_congr repeated_iff (and_congr checked_view
    (forall_congr' fun _ => exists_congr fun _ => and_congr repeated_iff checked_view))

def Failed (p : TypedSetSameResize.Program) (e : Element) (le : Bool) (b : Block) :=
  ∃ c, Repeated e le p.maximum b p.initial p.first.count false c ∧
    c = b ∧ Rejected e le (result e c) p.fallback

theorem failed_iff : Failed p e le b ↔ Denied p e le b :=
  exists_congr fun _ => and_congr repeated_iff (and_congr Iff.rfl rejected_iff)

theorem excludes (failed : Failed p e le b) (replay : Finish p e le b false) : False := by
  obtain ⟨c,⟨step,_⟩,_,_,_,incompatible⟩ := failed
  obtain ⟨d,⟨other,_⟩,matchView,_⟩ := replay
  have same := (Flow.Linear.trace_iff.mp step).symm.trans (Flow.Linear.trace_iff.mp other)
  cases (Prod.mk.inj (Option.some.inj same)).2
  exact incompatible matchView

def Trial (diagnostic : Bool) (p : TypedSetSameResize.Program) (e : Element) (le : Bool) :=
  ∃ h, Prepared e le p.maximum p.initial h ∧
    (let b := block e p.initial.length p.maximum h
     Finish p e le b true ∧
       (diagnostic = false → Finish p e le b false) ∧
       (diagnostic = true → Failed p e le b))

theorem trial_iff : Trial diagnostic p e le ↔
  ∃ h, Seed e le p.maximum p.initial h ∧
    (let b := block e p.initial.length p.maximum h
     Passes p e le b true ∧
       (diagnostic = false → Passes p e le b false) ∧
       (diagnostic = true → Denied p e le b ∧ ¬ Passes p e le b false)) := by
  constructor
  · rintro ⟨h,init,ok,fallback,bad⟩
    exact ⟨h,prepared_iff.mp init,finish_iff.mp ok,fun m => finish_iff.mp (fallback m),
      fun m => ⟨failed_iff.mp (bad m),fun run => excludes (bad m) (finish_iff.mpr run)⟩⟩
  · rintro ⟨h,init,ok,fallback,bad⟩
    exact ⟨h,prepared_iff.mpr init,finish_iff.mpr ok,fun m => finish_iff.mpr (fallback m),
      fun m => failed_iff.mpr (bad m).1⟩

end JsProof.Test262.TypedSetSameResizeComposition
