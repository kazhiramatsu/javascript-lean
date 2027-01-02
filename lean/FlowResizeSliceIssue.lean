import FlowLinearAsk
import FlowResizeSliceObserve
import FlowResizeSpanEffect
import FlowResizeStableTyped

/-! A slice step never resets bytes between calls. A fresh argument
conversion uses the original function and receiver, and retains the
phase while the constructor and source recheck run. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSlice
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Span}
  {b t : Block} {n i : Nat} {h u : Bytes}
open TypedRABSlice (factory current verdict output Piece Query)
open TypedSpeciesComposition (returning returning_ok fire dispatches)
open TypedSpeciesDefault (fresh)
open TypedRABCallback (home selected)
open Objects.TypedArrays.Window (Invoked Transfer)
variable {d : Bool} {piece : Piece} {q : Query} {want : Option (List Values.Datum)}
  {xs ys : List Query}
open IteratorSearch (update)
open IteratorResizeCallback (cells)
open TypedResizeComposition (snapshot)
open ResizeStable (validate)
open Flow.Linear (ask ask_iff)

abbrev Frame := Buffer × Block

structure Step (p : Piece) (e : Element) (le : Bool) (s : Buffer)
    (b : Block) (q : Query) (t : Block) : Prop where
  input : Trace (snapshot e le s b) () () ()
  accepted : Trace (validate (p.view.record e b)) () (.normal (p.view.record e b)) ()
  effect : ResizeSpan.Effect .slice p.view s q.args p.edit e le b t
  result : Observed p.view (p.span s q) e le b t q.want
  reset : TypedRABSlice.continueAt (update IteratorSearch.start) = IteratorSearch.start

def signal (r : Region) (a : Span) (e : Element) (b t : Block) (d : Bool)
    (want : Option (List Values.Datum)) : Code Frame Unit :=
  (isolate (home d) (invoke r a e b t)).bind fun receipt =>
    match want,receipt.1 with
    | none,.typeError | some _,.normal _ => .done ()
    | _,_ => .blocked "unexpected slice result"

theorem signal_run (obs : Observed r a e le b t want) (d : Bool) :
    Runs machine (signal r a e b t d want) (s,t) () (s,t) := by
  cases want with
  | none =>
    exact Runs.bind_iff.mpr ⟨(.typeError,selected d),(s,t),
      Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (obs d).2,rfl⟩,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩
  | some xs =>
    obtain ⟨n,call,_⟩ := obs
    refine Runs.bind_iff.mpr ⟨(verdict r a e t (some n),selected d),(s,t),
      Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (call d).2,rfl⟩,?_⟩
    dsimp only [verdict]
    by_cases empty : a.count = 0
    · rw [ite_eq_left empty]; exact .done
    · rw [ite_eq_right empty]; exact .done

def run (p : Piece) (e : Element) (d : Bool) (q : Query) : Code Frame Unit :=
  .read fun f =>
    let s := f.1
    let b := f.2
    let w := p.view.record e b
    ask (validate w) fun
      | .normal _ =>
        let req := TypedRABSpan.request .slice (cells p.view s) q.args
        (isolate b (ResizeSpan.applyEdit p.edit w req 0 (p.edit.size*e.bytes))).bind fun out =>
          match out.1.1 with
          | .normal span => .write (s.after p.edit.size,out.2)
              (signal p.view span e b out.2 d q.want)
          | _ => .blocked "index conversion failed"
      | _ => .blocked "invalid slice receiver"

theorem run_step (step : Step piece e le s b q t) (d : Bool) :
    Runs machine (run piece e d q) (s,b) () (s.after piece.edit.size,t) := by
  refine Runs.read_iff.mpr (ask_iff.mpr ⟨_,step.accepted,?_⟩)
  exact Runs.bind_iff.mpr ⟨((.normal (piece.span s q),update IteratorSearch.start),t),(s,b),
    Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp step.effect.setup,rfl⟩,
    Runs.write_iff.mpr (signal_run step.result d)⟩

end JsProof.Test262.ResizeSlice
