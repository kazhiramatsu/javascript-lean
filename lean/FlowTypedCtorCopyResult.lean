import FlowTypedCtorCopyShape

/-! A normal constructor result includes a source-preserving transfer
and an allocated ordinary object. The checked length is the one on the
result witness, not the source script's length expression. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopyComposition
open TypedCtorCopy
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (Path Route target geometry plan plan_iff normal)
open Objects.TypedArrays.Transfer (lane rawCopy)
open Objects.DataViews (Bytes zeros)
open TypedArrayResize (format)
open TypedFill (Same)
open TypedArrayFamily (Factory Features)
open DataViewFlow (Trace)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
variable {w dst : Witness} {le : Bool} {d e : Element} {f : Factory}
  {n i : Nat} {h k s t : Bytes} {p : TypedCtorCopy.Program}
open Objects.TypedArrays.Construction (Initialized)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff inherited inherited_iff)
open TypedArrayFamily (address)
open TypedArrayStates (targetId bufferId)
open TypedCtorNew (parent fresh)
open TypedCtorProto (calls)
open Objects.SpeciesConstructor (ctorKey)
variable {sep empty : Bool}

def deliver (w : Witness) (d : Element) (n : Nat) (le : Bool) (s : Bytes) : Code Unit Unit :=
  (isolate s (transfer w d le)).bind fun output =>
    require (output.1 = .normal (target d n destination)) <|
    require (w.length = some n ∧ (target d n destination).length = some n) <|
    require ((target d n destination).id ≠ w.id ∧
        (target d n destination).view.buffer ≠ w.view.buffer) <|
      place w.view.element d

theorem returned_path
    (live : w.length = some n)
    (run : Trace (transfer w d le) s (.normal (target d n destination)) t) :
    Initialized d (.copy w) (geometry n) := by
  have path := plan_iff.mp (Eq.refl (plan w d))
  rw [Trace,Flow.VM.execution_iff,transfer] at run
  dsimp only at run
  cases tag : plan w d <;> rw [tag] at path run
  · cases run
  · cases run
  · cases path with
    | cloned valid same => exact .copied live (congrArg Objects.TypedArrays.Species.big same)
  · cases path with
    | converted valid diff same => exact .copied live same

theorem deliver_iff (same : Same s zeros) :
    Trace (deliver w d n le s) () () () ↔ TypedCtorCopy.Result w d n le := by
  rw [deliver,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨status,h⟩,⟨⟩,exec,check⟩
    obtain ⟨answer,check⟩ := Flow.Linear.require_iff.mp check
    obtain ⟨⟨count,len⟩,check⟩ := Flow.Linear.require_iff.mp check
    obtain ⟨⟨id,buffer⟩,_⟩ := Flow.Linear.require_iff.mp check
    dsimp only at answer
    cases answer
    have ran := Flow.VM.execution_iff.mpr (isolate_iff.mp exec).1
    have init := returned_path count ran
    obtain ⟨⟨mem,ready,_⟩,_⟩ := observed init (Ne.symm buffer) same ran
    exact ⟨init,(Objects.TypedArrays.Copy.returned init destination).1,id,buffer,len,
      measured d n,mem,ready,visible _ _ _ _ _⟩
  · intro done
    obtain ⟨mem,ready,_⟩ := done.memory
    obtain ⟨last,ran,_⟩ := invoke ready.executed same
    have count : w.length = some n := by
      have init := done.initialized
      cases init with
      | copied good => exact good
    exact ⟨(.normal (target d n destination),last),(),isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp ran,rfl⟩,Flow.Linear.require_iff.mpr ⟨rfl,
      Flow.Linear.require_iff.mpr ⟨⟨count,done.length⟩,
      Flow.Linear.require_iff.mpr ⟨⟨done.receiver,done.buffer⟩,Flow.VM.execution_iff.mp
        (placed _ _)⟩⟩⟩⟩

def shape (w : Witness) (d : Element) (n : Nat) (le : Bool) (s : Bytes) (first sep : Bool) :
    Code Unit Unit :=
  (deliver w d n le s).bind fun _ =>
  (geometryChecks w d n first).bind fun _ =>
  (checkBuffer w d n sep).bind fun _ =>
  identity w.view.element d

theorem shape_iff {first : Bool} (same : Same s zeros) :
    Trace (shape w d n le s first sep) () () () ↔ TypedCtorCopy.Result w d n le ∧
      (sep = true → w.view.buffer ≠ (target d n destination).view.buffer) := by
  rw [shape,followed,deliver_iff same,followed,geometry_iff,followed,checkBuffer_iff]
  constructor
  · exact fun h => ⟨h.1,h.2.2.1⟩
  · rintro ⟨ready,apart⟩
    obtain ⟨_,_,graph⟩ := ready.memory
    exact ⟨ready,ready.receiver,apart,identity_iff.mpr graph⟩

end JsProof.Test262.TypedCtorCopyComposition
