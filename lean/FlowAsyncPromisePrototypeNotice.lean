import FlowAsyncPromisePrototypeLink
import FlowPromiseNativeJobs
import Test262AsyncPromisePrototypeRun

/-!
Only a captured method needs an extra job to arrive at the first
observer. The inherited getter throws synchronously and the indexed
case has already consumed its aggregate job before this boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromisePrototypeComposition
open AsyncPromisePrototype
open PromiseMethod (World Job)
open AsyncPromiseOrder (State Group)
open Flow.Linear (Code effect store machine expansion fetch insist isolate)


def advance : Pattern → Code World Unit
  | .inherited .call => PromiseNative.tick
  | _ => .done ()

theorem advance_eq (p : Pattern) (r : Ready) :
    store (advance p) r.world = stepToNotice p r := by
  cases p with
  | indexed => rfl
  | inherited hook =>
    cases hook with
    | get => rfl
    | call => exact one PromiseNative.processor r.world

def openFile (f : File) : Code World Ready :=
  (isolate initial (launch f)).bind fun pair => .write pair.1.world <|
    (advance f.change).bind fun _ => .done pair.1

theorem open_iff {f : File} {r : Ready} {t : World} :
    effect (openFile f) {} = some (r,t) ↔
      f.launch = some r ∧ stepToNotice f.change r = some t := by
  rw [openFile,Flow.Linear.sequence,Flow.Linear.isolate_eq,launch_eq]
  cases f.launch with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h
  | some a =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [effect,Flow.Linear.resume,advance_eq]
    constructor
    · intro h
      cases next : stepToNotice f.change a with
      | none => rw [next] at h; cases h
      | some w =>
        rw [next] at h; cases h
        exact ⟨rfl,next⟩
    · rintro ⟨h,seen⟩
      cases h
      rw [seen]; rfl

theorem arrive (f : File) :
    ∃ r t, Flow.VM.Trace expansion (Flow.VM.start (openFile f) {})
      (Flow.VM.start (.done r) t) ∧ Arrived f r t := by
  obtain ⟨r,t,launched,step,done⟩ := arrival f
  exact ⟨r,t,Flow.Linear.trace_iff.mpr (open_iff.mpr ⟨launched,step⟩),done⟩

theorem after_delete (f : File) (call : f.change = .inherited .call) :
    ∃ (r : Ready) (t : World), Flow.VM.Trace expansion (Flow.VM.start (launch f) initial)
        (Flow.VM.start (.done r) r.heap) ∧
      r.world.getThen (.object result) = .none ∧
      r.world.tasks.queue = [PromiseMethod.deferredJob r.group.cap.dest (.object result) captured] ∧
      Flow.Runs machine PromiseNative.tick r.world () t ∧
      t.tasks.lookup r.group.cap.dest = some (.settled (.fulfilled (.object sentinel))) := by
  obtain ⟨r,t,launched,step,done⟩ := arrival f
  have queue := done.original
  have settled := done.settled
  unfold fromQueue at queue
  rw [call] at queue step settled
  exact ⟨r,t,launch_iff.mpr launched,done.restored,queue,PromiseNative.tick_iff.mpr step,settled⟩

end JsProof.Test262.AsyncPromisePrototypeComposition
