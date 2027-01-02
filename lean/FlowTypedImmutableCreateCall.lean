import FlowTypedImmutableBound
import FlowTypedImmutableOutcome

/-! The source paths consume respectively three, five and eight
frames through validation. Inspect the terminal log against the
original expected column before any later call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableCreateFlow
open TypedImmutableCreate (IteratorData State Memory Event operations start destination
  point one pair exhausted via ofItems clear)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (Context Frame)
open Objects.TypedArrays.Immutable.Machine (Pending)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
variable {ctx : Context} {h t : Memory} {d : IteratorData} {e : Element} {out : Pending State}
  {events : Column} {q : Frame} {p : TypedImmutableCreate.Program}
set_option exponentiation.threshold 4096
open Flow.Linear (require require_iff ask_iff)
open Objects.TypedArrays.Immutable.Machine (pause)

def check (events : Column) : Frame × Column → Code Memory Unit
  | (.stop .validate .typeError, xs) => require (xs = events) (.done ())
  | _ => .blocked "validation failure required"

def invokeAt (w : Objects.TypedArrays.Immutable.World) (e : Element) (d : IteratorData)
    (ctx : Context) (n : Nat) (events : Column) : Code Memory Unit :=
  (logAt w e d ctx n).bind (check events)

def invoke (e : Element) (d : IteratorData) (ctx : Context) (n : Nat)
    (events : Column) : Code Memory Unit := (capture e d ctx n).bind (check events)

theorem invoke_run {n : Nat} (ok : Failure e d ctx h out events)
    (bound : pause ctx (operations d (destination e) e) n h .start = some out) :
    Runs machine (invoke e d ctx n events) h () out.heap := by
  have terminal := stops_iff.mp ((ok.terminal _ _).mpr ⟨rfl,rfl⟩)
  have finish := Flow.TypedPause.finish_at (models d e) bound terminal
  exact Runs.bind_iff.mpr ⟨(.stop .validate .typeError,events),out.heap,
    Runs.bind_iff.mpr ⟨_,_,finish,.read (ask_iff.mpr ⟨_,ok.logged,.done⟩)⟩,
    require_iff.mpr ⟨rfl,.done⟩⟩

theorem item_call (ok : Failure e d ofItems (point {}) pair events) :
    Runs machine (invoke e d ofItems 3 events) (point {}) () pair.heap := invoke_run ok rfl

theorem length_call (ok : Failure e d (via 6) (point {}) one events) :
    Runs machine (invoke e d (via 6) 5 events) (point {}) () one.heap := invoke_run ok rfl

theorem exhausted_call (ok : Failure e d (via 7) (clear one.heap) (exhausted d) events) :
    Runs machine (invoke e d (via 7) 8 events) (clear one.heap) () (exhausted d).heap :=
  invoke_run ok rfl

end JsProof.Test262.ImmutableCreateFlow
