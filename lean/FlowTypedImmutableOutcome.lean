import FlowTypedImmutableInspect
import FlowLinearAsk

/-! Compare all reachable results and record the exact event words
from the terminal heap. The existential budget selects a finite run,
with no guessed bound on the number of iterator steps. -/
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
open TypedImmutableCreate (Failed)
open Flow.Linear (ask ask_iff)
open Flow.TypedPause (run pause)
open Objects.TypedArrays.Immutable.Machine (Ends)

def runAt (w : Objects.TypedArrays.Immutable.World) (e : Element) (d : IteratorData)
    (ctx : Context) (n : Nat) : Code Memory Frame :=
  run (port d e) ctx (operations d w e) (fun _ => w.locked) n

def attempt (e : Element) := runAt (destination e) e

def Stops (e : Element) (d : IteratorData) (ctx : Context) (h t : Memory) (q : Frame) :=
  ∃ n, Trace (attempt e d ctx n) h q t

theorem stops_iff : Stops e d ctx h t q ↔
    Ends ctx (operations d (destination e) e) (fun _ => (destination e).locked) h t q :=
  Flow.TypedPause.ends_iff (models d e)

structure Failure (e : Element) (d : IteratorData) (ctx : Context) (h : Memory)
    (out : Pending State) (events : Column) : Prop where
  selected : ∃ n, Trace (pause (port d e) ctx (operations d (destination e) e) n .start) h out out.heap
  immutable : Trace (lockCheck e out.value) out.heap (.denied .immutable) out.heap
  live : Trace (ordinary e d out) () (.normal (full e 2 1)) ()
  terminal : ∀ t q, Stops e d ctx h t q ↔ t = out.heap ∧ q = .stop .validate .typeError
  logged : Trace (labels out.heap.extra.events) () events ()

theorem failure_iff : Failure e d ctx h out events ↔ Failed e d ctx h out events := by
  constructor
  · exact fun x => ⟨(Flow.TypedPause.reaches_iff (models d e)).mp x.selected,locked_iff.mp x.immutable,
      live_iff.mp x.live,fun t q => stops_iff.symm.trans (x.terminal t q),log_iff.mp x.logged⟩
  · exact fun x => ⟨(Flow.TypedPause.reaches_iff (models d e)).mpr x.selected,locked_iff.mpr x.immutable,
      live_iff.mpr x.live,fun t q => stops_iff.trans (x.terminal t q),log_iff.mpr x.logged⟩

def logAt (w : Objects.TypedArrays.Immutable.World) (e : Element) (d : IteratorData) (ctx : Context) (n : Nat) : Code Memory (Frame × Column) :=
  (runAt w e d ctx n).bind fun result =>
    .read fun t => ask (labels t.extra.events) fun logged => .done (result,logged)

def capture (e : Element) := logAt (destination e) e

theorem captured (ok : Failure e d ctx h out events) :
    ∃ n, Trace (capture e d ctx n) h (.stop .validate .typeError,events) out.heap := by
  obtain ⟨n,stop⟩ := (ok.terminal _ _).mpr ⟨rfl,rfl⟩
  exact ⟨n,Flow.VM.execution_iff.mpr <| Runs.bind_iff.mpr
    ⟨_,_,Flow.VM.execution_iff.mp stop,.read (ask_iff.mpr ⟨_,ok.logged,.done⟩)⟩⟩

end JsProof.Test262.ImmutableCreateFlow
