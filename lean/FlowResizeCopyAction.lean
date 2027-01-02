import FlowResizeCopyEdition

/-! Run the exception path through conversion but skip the move. A
successful call executes the clipped byte walk on the post-hook store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeCopy
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABCopy (Scenario Action Call tracking updated written moved values layout result)
open IteratorSearch (start)
open IteratorStable (empty)
open TypedResizeComposition (snapshot snapshot_iff)
open Objects.ArrayRange (Copy)
open Values (Datum)
variable {e : Element} {le : Bool} {r : Scenario} {s u y : Buffer}
  {b t z : Block} {q : Call} {c : Copy} {p : Option Copy} {a : Action}
  {want : List Datum} {xs ys : List Action}
open TypedResizeComposition (adjust adjust_iff)
open Flow.TypedRanges (Moves walk26 walk26_iff lanes26)

inductive Step (r : Scenario) (e : Element) (le : Bool) (s : Buffer) (b : Block) :
    Action → Buffer → Block → Prop where
  | assign {t : Block} : ResizeAccess.Fill e le .linear 0 4 s b t → Step r e le s b .assign (updated s) t
  | reset {t : Block} : Trace (adjust 0 (4*e.bytes) true) b true t → Step r e le s b .reset (s.after 4) t
  | throws {t : Block} {q : Call} : Checked r s q none → Hook r s e le b t →
      Step r e le s b (.throws q) (r.after s) t
  | returned {t : Block} {q : Call} {c : Copy} {want : List Datum} : Checked r s q (some c) → Hook r s e le b t →
      Moves (walk26 (tracking.view e) c (r.after s).size) t.data
        (written e t c (r.after s).size).data →
      Observation (moved (r.after s) c) e le (written e t c (r.after s).size) want →
      Step r e le s b (.returned q want) (moved (r.after s) c) (written e t c (r.after s).size)

theorem step_iff : Step r e le s b a u t ↔ TypedRABCopy.Step r e le s b a u t := by
  constructor
  · intro run
    cases run with
    | assign h => exact .assign (ResizeAccess.fill_iff.mp h)
    | reset h => exact .reset (adjust_iff.mp h)
    | throws h hook => exact .throws (checked_iff.mp h) (hook_iff.mp hook)
    | returned h hook copied check =>
      exact .returned (checked_iff.mp h)
        (hook_iff.mp hook) (lanes26 copied) (observation_iff.mp check)
  · intro run
    cases run with
    | assign h => exact .assign (ResizeAccess.fill_iff.mpr h)
    | reset h => exact .reset (adjust_iff.mpr h)
    | throws h hook => exact .throws (checked_iff.mpr h) (hook_iff.mpr hook)
    | returned h hook _ check =>
      exact .returned (checked_iff.mpr h)
        (hook_iff.mpr hook) (walk26_iff.mpr rfl) (observation_iff.mpr check)

def continueWith (r : Scenario) (s : Buffer) (q : Call)
    (k : Option Copy → Code Buffer Unit) : Code Buffer Unit :=
  (isolate start (check r s q)).bind fun result => k result.1

theorem continued {k : Option Copy → Code Buffer Unit} (h : Checked r s q p)
    (run : Runs machine (k p) s () u) : Runs machine (continueWith r s q k) s () u := by
  obtain ⟨mem,issued⟩ := h
  exact Runs.bind_iff.mpr ⟨(p,mem),s,Flow.Linear.isolate_iff.mpr
    ⟨Flow.VM.execution_iff.mp issued,rfl⟩,run⟩

def act (r : Scenario) : Action → Code Buffer Unit
  | .assign => .read fun s => .write (updated s) (.done ())
  | .reset => .read fun s => .write (s.after 4) (.done ())
  | .throws q => .read fun s => continueWith r s q fun
    | none => .write (r.after s) (.done ())
    | _ => .blocked "expected rejection"
  | .returned q want => .read fun s => continueWith r s q fun
    | some c => .write (moved (r.after s) c) <| .read fun next =>
        require (values next = want) (.done ())
    | _ => .blocked "unexpected rejection"

theorem projects (run : Step r e le s b a u t) : Runs machine (act r a) s () u := by
  cases run with
  | assign | reset => exact .read (.write .done)
  | throws h _ => exact .read (continued h (.write .done))
  | returned h _ _ obs =>
    exact .read (continued h (.write (.read (require_iff.mpr ⟨obs.same,.done⟩))))

end JsProof.Test262.ResizeCopy
