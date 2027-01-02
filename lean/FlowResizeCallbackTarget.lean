import FlowResizeCallbackTyped
import FlowTypedSpeciesReturn
import FlowTypedCallbackInit

/-! Allocate the destination by species selection and constructor
invocation. Check every emitted cell through the byte writer, including
the zero-length output. No destination aliases the source object. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeClosure
open IteratorResizeCallback
open IteratorResize (written extent)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element Witness)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open TypedArrayResize (format)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {e : Element} {le big derived : Bool} {before after : Block} {c : Case}
  {arg : Objects.ArrayCallback.Invocation} {z : Trail IteratorResizeCallback.State}
open TypedRABCallback (Creates home selected source Stored)
open TypedSpeciesDefault (fresh)
open TypedSpeciesComposition (allocate allocate_iff)
open DataViewFlow (Trace)
open Flow.Linear (isolate isolate_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedArrayFactoryComposition (required)
variable {w : Witness} {n : Nat} {xs : ByteConversions.Column}

def produce (w : Witness) (n : Nat) :=
  let dst := fresh w.view.element n
  assertResult (allocate 2 (.size n) dst id (source w)) (.normal dst)

theorem chosen :
    Trace (produce w n) (home derived) () (selected derived) ∧
      (selected derived).extra.calls = [⟨15,.object 2,[]⟩] := by
  rw [produce]
  dsimp only
  rw [assert_iff,Trace,Flow.VM.execution_iff,allocate_iff]
  exact ⟨(TypedRABCallback.creates w n derived).1,(TypedRABCallback.choose derived).2⟩

def create (w : Witness) (n : Nat) (derived : Bool) : Code Unit Unit :=
  let dst := fresh w.view.element n
  (isolate (home derived) (produce w n)).bind fun _ =>
    require (dst.length = some n ∧ dst.id ≠ (source w).id) (.done ())

theorem create_iff : Trace (create w n derived) () () () ↔ Creates w n derived := by
  rw [create,Trace,Flow.VM.execution_iff]
  dsimp only
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,t⟩,_,exec,check⟩
    obtain ⟨made,rfl⟩ := isolate_iff.mp exec
    cases (made.deterministic (Flow.VM.execution_iff.mp chosen.1)).2
    have target := assert_iff.mp (Flow.VM.execution_iff.mpr made)
    exact ⟨allocate_iff.mp (Flow.VM.execution_iff.mp target),(require_iff.mp check).1⟩
  · rintro ⟨made,valid⟩
    exact ⟨((),selected derived),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp
      (assert_iff.mpr (Flow.VM.execution_iff.mpr (allocate_iff.mpr made))),rfl⟩,
      require_iff.mpr ⟨valid,.done⟩⟩

def store (e : Element) (le : Bool) (n : Nat) (xs : ByteConversions.Column) : Code Unit Unit :=
  require (xs.length = n) <|
    (isolate zeros (TypedFill.fill (fresh e n) le 0 xs)).bind fun _ => .done ()

theorem store_iff : Trace (store e le n xs) () () () ↔ Stored e le n xs := by
  rw [store,required,Stored]
  apply and_congr Iff.rfl
  rw [Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,mem⟩,_,exec,_⟩
    have writes := TypedFill.filled (Flow.VM.execution_iff.mpr (isolate_iff.mp exec).1)
    exact ⟨mem,writes,fun i x found => by
      have value := writes.read found
      rw [Nat.zero_add] at value
      exact value⟩
  · rintro ⟨mem,writes,_⟩
    obtain ⟨t,ran,_⟩ := TypedFill.canonical writes
    exact ⟨((),t),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,.done⟩

end JsProof.Test262.ResizeClosure
