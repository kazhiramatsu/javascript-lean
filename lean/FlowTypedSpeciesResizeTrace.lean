import FlowTypedSpeciesMinimumRun
import FlowTypedSpeciesEdit
import FlowLinearComponent
import FlowSeries

/-! Species edits act on the ordinary heap. Shrink acts independently
on the destination block. Their composition preserves source order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesResizeComposition
open TypedSpecies (Memory Began Failure original initial)
open TypedSpecies (customId resultId projected ops selection sourceBuffer outputBuffer)
open TypedSpeciesResize
open Objects.Resizable (Block Resize resized)
open Objects.TypedArrays (validate)
open Objects.DataViews (Bytes)
open Objects.SpeciesConstructor (Selected)
open TypedSpeciesComposition (edit edit_iff)
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)
variable {op : TypedSpecies.Op} {n : Nat}
variable {b c : Block} {xs ys : List Event}
abbrev Combined := Memory × Block

def left : Flow.Linear.Projection Memory Combined :=
  Flow.Linear.projection Prod.fst (fun s m => (m,s.2))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def step : Event → Flow.Linear.Code Combined Unit
  | .edit e => left.lift id (edit e)
  | .shrink => .read fun s => .write (s.1,resized outputBuffer s.2 0) (.done ())

theorem edit_step {e : TypedSpecies.Edit} :
    Flow.Runs machine (step (.edit e)) (h,b) () (t,c) ↔
    TypedSpecies.Changed h e t ∧ b = c := by
  rw [step,Flow.Linear.lift_iff]
  exact ⟨fun ⟨ran,same⟩ => ⟨edit_iff.mp ran,congrArg Prod.snd same⟩,
    fun ⟨ok,same⟩ => ⟨edit_iff.mpr ok,congrArg (Prod.mk t) same⟩⟩

theorem shrink_iff :
    Flow.Runs machine (step .shrink) (h,b) () (t,c) ↔
    Resize outputBuffer b 0 true (true,c) ∧ h = t := by
  rw [step,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
  constructor
  · rintro ⟨_,eq⟩
    cases eq
    exact ⟨.transferred (Nat.zero_le _),rfl⟩
  · rintro ⟨ok,rfl⟩; cases ok; exact ⟨rfl,rfl⟩

def Run (h : Memory) (b : Block) (xs : List Event) (t : Memory) (c : Block) :=
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile step xs) (h,b))
    (Flow.VM.start (.done ()) (t,c))

theorem run_iff : Run h b xs t c ↔ Trace h b xs t c := by
  rw [Run,Flow.VM.execution_iff]
  induction xs generalizing h b with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · intro eq; cases eq; exact .nil
    · intro done; cases done; rfl
  | cons op rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨⟨mid,buffer⟩,first,more⟩
      cases op with
      | edit =>
        obtain ⟨ok,rfl⟩ := edit_step.mp first
        exact .edit ok (ih.mp more)
      | shrink =>
        obtain ⟨ok,rfl⟩ := shrink_iff.mp first
        exact .shrink ok (ih.mp more)
    · intro run
      cases run with
      | edit ok tail => exact ⟨(_,_),edit_step.mpr ⟨ok,rfl⟩,ih.mpr tail⟩
      | shrink ok tail => exact ⟨(_,_),shrink_iff.mpr ⟨ok,rfl⟩,ih.mpr tail⟩

theorem append_iff :
    Run h b (xs ++ ys) t c ↔ ∃ m r, Run h b xs m r ∧ Run m r ys t c := by
  rw [Run,Flow.Series.trace_append]
  exact ⟨fun ⟨⟨m,r⟩,one,two⟩ => ⟨m,r,one,two⟩,fun ⟨m,r,one,two⟩ => ⟨(m,r),one,two⟩⟩

end JsProof.Test262.TypedSpeciesResizeComposition
