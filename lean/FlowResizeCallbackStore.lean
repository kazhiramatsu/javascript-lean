import FlowResizeCallbackBody
import FlowResizeIterationOpen
import FlowTypedCallbackCalled

/-! A callback reads the old block until its trigger and the new block
after it. Prove the resize effect for a particular logged invocation,
not only the existence of the final two snapshots. -/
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
open TypedResizeComposition (snapshot snapshot_iff adjust adjust_iff)
open DataViewFlow (Trace)
open Objects.ArrayCallback (Event)

def Storage (c : Case) (e : Element) (le : Bool) (before after : Block) :=
  Trace (snapshot e le (written 4) before) () () () ∧
  Trace (adjust 0 (c.change.size*e.bytes) true) before true after ∧
  Trace (snapshot e le ((written 4).after c.change.size) after) () () ()

theorem storage_iff : Storage c e le before after ↔ Physical c e le before after := by
  rw [Storage,snapshot_iff,adjust_iff,snapshot_iff]
  exact ⟨fun ⟨a,b,d⟩ => ⟨a,b,d⟩,fun h => ⟨h.original,h.change,h.updated⟩⟩

def Applied (c : Case) (e : Element) (before after : Block) (h t : Memory)
    (arg : Objects.ArrayCallback.Invocation) (reply : Objects.Completion Objects.Value) :=
  ∃ cell value, c.handler.cell arg.args = some cell ∧ normalize cell = some value ∧
    reply = .normal (c.handler.answer.value (format e).big cell) ∧
    t.extra.logRev = value :: h.extra.logRev ∧
    if h.extra.resized = false ∧ h.extra.logRev.length + 1 = c.change.after then
      Trace (adjust 0 (c.change.size*e.bytes) true) (phase before after h) true
        (phase before after t)
    else phase before after h = phase before after t

theorem ordinary_change (store : Storage c e le before after)
    (steps : Objects.ArrayCallback.Executes (c.ops (format e).big) initial c.request z)
    {event : Event} (mem : event ∈ z.events) (named : event.call = some arg) :
    ∃ h t reply, Trace (ordinary (format e).big c arg) h reply t ∧
      Applied c e before after h t arg reply := by
  obtain ⟨h,⟨reply,t⟩,cell,d,hit,read,norm,ret,log,changed⟩ :=
    (storage_iff.mp store).called steps mem named
  refine ⟨h,t,reply,Flow.Linear.trace_iff.mpr
    ((ordinary_ok c _ arg h).trans hit),cell,d,read,norm,ret,log,?_⟩
  split <;> rename_i due
  · rw [ite_eq_left due] at changed
    exact adjust_iff.mpr changed
  · rw [ite_eq_right due] at changed
    exact changed

def current (c : Case) (e : Element) (le : Bool) (before after : Block) :
    Flow.Callback.Typed.Read TypedRABCallback.State :=
  fun h i => some ((concrete c.view.region e le
    (phase before after (TypedRABCallback.project h)) i).getD .undef)

theorem reads (store : Storage c e le before after) :
    Typed.Supports (typed (format e).big) c (current c e le before after)
      (TypedRABCallback.machine c (format e).big) :=
  ⟨fun h i _ => (TypedRABCallback.at_phase (storage_iff.mp store) h i).symm,typed_ok c _⟩

theorem typed_change {out : Trail TypedRABCallback.State} (store : Storage c e le before after)
    (steps : Typed.Trace (typed (format e).big) c (current c e le before after)
      (TypedRABCallback.machine c (format e).big) TypedRABCallback.initial out)
    {event : Event} (mem : event ∈ out.events) (named : event.call = some arg) :
    ∃ h t reply, Trace (typed (format e).big c arg) h reply t ∧
      h.extra.output = t.extra.output ∧
      Applied c e before after (TypedRABCallback.project h) (TypedRABCallback.project t)
        arg reply := by
  obtain ⟨h,reply,t,hit,run⟩ := steps.called (reads store) mem named
  obtain ⟨cell,d,read,norm,ret,log,changed⟩ :=
    TypedRABCallback.during (h:=h) (arg:=arg) (storage_iff.mp store) hit
  refine ⟨h,t,reply,run,(destination_unchanged run).symm,cell,d,read,norm,ret,log,?_⟩
  change (if h.extra.source.resized = false ∧
    h.extra.source.logRev.length + 1 = c.change.after then _ else _)
  split <;> rename_i due
  · rw [ite_eq_left due] at changed
    exact adjust_iff.mpr changed
  · rw [ite_eq_right due] at changed
    exact changed

end JsProof.Test262.ResizeClosure
