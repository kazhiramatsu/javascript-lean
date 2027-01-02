import FlowResizeEditBorrowed
import FlowResizeEditCheck
import FlowTypedRABSequenceMutate

/-! The ordinary range call is isolated on the receiver's backing
store and returns that receiver. Carry its updated cells to the
next instruction. Other instructions preserve their own byte trails. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeEdit
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory base ops)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
open IteratorResizeEdit (Command doubled)
open IteratorRegrow (Views)
open Flow.Linear (isolate isolate_iff)
variable {a : Command} {vs : Views}

def call (r : Region) (e : Element) (j : Job) : Code Buffer Unit :=
  .read fun s =>
    let n := (recipe r s (format e).big j).script.length
    (isolate (memory s) (Flow.RangeSchedule.invoke (methods r (format e).big)
      (j.request (format e).big) n)).bind fun result =>
        match result.1 with
        | .normal (.object i) => Flow.Linear.require (i = owner)
            (.write result.2.extra (.done ()))
        | _ => .blocked "expected receiver"

theorem called (ok : Borrowed r j e le s b t d) : Runs machine (call r e j) s () t := by
  obtain ⟨w,_,rfl,run,_⟩ := observations ok
  exact .read (Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp run,rfl⟩,
    Flow.Linear.require_iff.mpr ⟨rfl,.write .done⟩⟩)

def command (vs : Views) (e : Element) : Command → Code Buffer Unit
  | .update m => ResizeSequence.mutate m
  | .writeData => ResizeSequence.mutate doubled
  | .call x j => call (vs.get x) e j
  | .check src xs => check vs e xs src

def Action (vs : Views) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (t : Buffer) (d : Block) : Command → Prop
  | .update m => ResizeAccess.Changed e le s b m d ∧ t = m.apply s
  | .writeData => ResizeAccess.Changed e le s b doubled d ∧ t = doubled.apply s
  | .call x j => Borrowed (vs.get x) j e le s b t d
  | .check src xs => Observed vs s e le b xs src ∧ t = s ∧ d = b

theorem action_iff :
    Action vs s e le b t d a ↔ a.Runs vs s e le b t d := by
  cases a with
  | update | writeData => exact and_congr ResizeAccess.changed_iff Iff.rfl
  | call => exact borrowed_iff
  | check => exact and_congr observed_iff Iff.rfl

theorem commanded (image : Image e le s b) (one : Action vs s e le b t d a) :
    Runs machine (command vs e a) s () t := by
  cases a with
  | update | writeData =>
    rw [one.2]
    exact ResizeSequence.mutates image one.1
  | call => exact called one
  | check =>
    rw [one.2.1]
    exact checked image one.1

end JsProof.Test262.ResizeEdit
