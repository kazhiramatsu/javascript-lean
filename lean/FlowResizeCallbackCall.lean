import FlowResizeCallbackOrder
import FlowLinearPair

/-! Setup and finalization are independent of the callback's scratch
heap. The paired machine isolates those stages while the request
machine visits cells against the live capacity selected by the log. -/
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
open Flow.Linear.Pair (Combined expand left right left_then right_then)
open TypedRABCallback (Creates Stored validated)
open TypedSpeciesDefault (fresh)
open DataViewFlow (Trace)
variable {out : Trail TypedRABCallback.State}

abbrev Loop := Profile.State TypedRABCallback.State
abbrev Task := Combined Unit Loop (Case × Profile.Call) Flow.Reply
def runner (e : Element) := Entry.machine (typed (format e).big)
abbrev vm (e : Element) := Flow.plain (expand (S:=Unit) (runner e).expand)

def dispatch (c : Case) (e : Element) (le : Bool) (before after : Block)
    (derived : Bool) : Task (Objects.Completion Objects.Value) :=
  let q := TypedRABCallback.machine c (format e).big
  (left (setup c e before derived)).bind fun _ =>
    (right (Typed.walk c (current c e le before after) q q.loop.begin 0 q.length)).bind fun result =>
      .read fun w =>
        let trail := ⟨result,w.2.heap,w.2.log.reverse⟩
        (left (finish c e le before after derived trail)).bind fun _ => .done result

def Dispatch (c : Case) (e : Element) (le : Bool) (before after : Block)
    (derived : Bool) (out : Trail TypedRABCallback.State) :=
  Flow.VM.Trace (vm e).expand
    (Flow.VM.start (dispatch c e le before after derived) ((),⟨TypedRABCallback.initial,[]⟩))
    (Flow.VM.start (.done out.result) ((),⟨out.heap,out.events.reverse⟩))

theorem dispatch_iff :
    Dispatch c e le before after derived out ↔
      Trace (setup c e before derived) () () () ∧
      Typed.Trace (typed (format e).big) c (current c e le before after)
        (TypedRABCallback.machine c (format e).big) TypedRABCallback.initial out ∧
      Trace (finish c e le before after derived out) () () () := by
  rw [Dispatch,Flow.VM.execution_iff,dispatch,Typed.Trace,Flow.VM.execution_iff]
  dsimp only
  change Runs (vm e) _ _ _ _ ↔ _
  rw [left_then]
  constructor
  · rintro ⟨⟨⟩,⟨⟩,init,rest⟩
    obtain ⟨reply,loop,run,read⟩ := right_then.mp rest
    obtain ⟨⟨⟩,⟨⟩,res,done⟩ := left_then.mp (Runs.read_iff.mp read)
    obtain ⟨rfl,eq⟩ := Runs.done_iff.mp done
    cases eq
    dsimp only at res
    rw [List.reverse_reverse] at res
    exact ⟨Flow.Linear.trace_iff.mpr init,run,Flow.Linear.trace_iff.mpr res⟩
  · rintro ⟨init,run,res⟩
    refine ⟨(),(),Flow.Linear.trace_iff.mp init,right_then.mpr ⟨_,_,run,.read
      (left_then.mpr ⟨(),(),?_,.done⟩)⟩⟩
    dsimp only
    rw [List.reverse_reverse]
    exact Flow.Linear.trace_iff.mp res

def Executed (c : Case) (e : Element) (le : Bool) (before after : Block)
    (derived : Bool) (out : Trail TypedRABCallback.State) :=
  Storage c e le before after ∧ Dispatch c e le before after derived out

theorem execution_iff : Executed c e le before after derived out ↔
    TypedRABCallback.Execution c e le before after derived out := by
  rw [Executed,dispatch_iff,setup_iff,finish_iff]
  constructor
  · rintro ⟨store,⟨entry,prior⟩,run,post,mapped,asserted⟩
    have steps := (typed_physical store).mp ⟨run,asserted⟩
    have data := storage_iff.mp store
    refine ⟨entry,prior,steps,data,fun _ mem => TypedRABCallback.visited data steps.execution mem,
      ?_,post,fun _ => TypedSpeciesDefault.fresh_length _ _,mapped⟩
    intro answer cell
    rw [answer]
    exact typed_zero _ _ _
  · intro old
    have store := storage_iff.mpr old.data
    obtain ⟨run,obs⟩ := (typed_physical store).mpr old.steps
    exact ⟨store,⟨old.validatedEntry,old.mapBefore⟩,run,old.filteredAfter,old.mapped,obs⟩

end JsProof.Test262.ResizeClosure
