import FlowQueue

/-!
Reactions whose handlers are themselves programs. The handler can enter
arbitrary requests on the same stack, including synchronous JavaScript
and other queues. The only assumption is exact behavior for a *single*
dequeued job. Neither an empty-queue assumption nor a bound on newly
enqueued jobs is required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.QueueComposition
open Reactions (Engine)
open Flow (Runs)

structure Scheduler (S J Q R : Type) where
  signal : Q
  pack : List J → R
  unpack : R → Option (List J)
  reply : ∀ xs, unpack (pack xs) = some xs
  handle : J → Flow.Plan S Q R Unit

namespace Scheduler
variable {S J Q R : Type} {sys : Flow.System S Q R} {e : Engine S J}

def drain (l : Scheduler S J Q R) : Flow.Plan S Q R (List J) :=
  .request l.signal fun o =>
    match l.unpack o with
    | none => .blocked "unexpected drain result"
    | some jobs => .done jobs

def tick (l : Scheduler S J Q R) (e : Engine S J) : Flow.Plan S Q R (List J) :=
  .read fun s =>
    match e.queue s with
    | [] => .done []
    | j :: _ => .write (e.pop s) <|
        (l.handle j).bind fun _ => l.drain.bind fun tail => .done (j :: tail)

def dispatch (l : Scheduler S J Q R) (e : Engine S J) : Flow.Plan S Q R R :=
  (l.tick e).bind fun xs => .done (l.pack xs)

structure Fits (l : Scheduler S J Q R) (e : Engine S J) (sys : Flow.System S Q R) : Prop where
  openQueue : ∀ s, sys.permit l.signal s
  expansion : sys.expand l.signal = l.dispatch e
  job : ∀ j s t, Runs sys (l.handle j) s () t ↔ e.handle s j = some t

variable {l : Scheduler S J Q R} {s t : S} {jobs : List J} {j : J} {js : List J}

theorem Fits.enter (fit : l.Fits e sys) :
    Runs sys l.drain s jobs t ↔ Runs sys (l.tick e) s jobs t := by
  rw [drain,Runs.request_iff,fit.expansion,dispatch]
  constructor
  · rintro ⟨_,r,u,seen,last⟩
    obtain ⟨xs,v,step,done⟩ := Runs.bind_iff.mp seen
    cases done
    rw [l.reply] at last
    cases last
    exact step
  · intro step
    refine ⟨fit.openQueue _,_,_,Runs.bind_iff.mpr ⟨_,_,step,.done⟩,?_⟩
    rw [l.reply]
    exact .done

theorem Fits.idle (fit : l.Fits e sys) (empty : e.queue s = []) :
    Runs sys l.drain s jobs t ↔ [] = jobs ∧ s = t := by
  rw [fit.enter,tick,Runs.read_iff,empty]
  exact Runs.done_iff

theorem Fits.head (fit : l.Fits e sys) (head : e.queue s = j :: js) :
    Runs sys l.drain s jobs t ↔
      ∃ u tail, e.handle (e.pop s) j = some u ∧
        Runs sys l.drain u tail t ∧ j :: tail = jobs := by
  rw [fit.enter,tick,Runs.read_iff,head]
  rw [Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,first,rest⟩
    obtain ⟨tail,_,next,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨same,rfl⟩ := Runs.done_iff.mp last
    exact ⟨_,_,(fit.job _ _ _).mp first,next,same⟩
  · rintro ⟨u,tail,job,next,rfl⟩
    exact ⟨(),_,(fit.job _ _ _).mpr job,Runs.bind_iff.mpr ⟨_,_,next,.done⟩⟩

theorem Fits.exact (fit : l.Fits e sys) :
    Runs sys l.drain s jobs t ↔ Reactions.Runs e s jobs t := by
  constructor
  · intro h
    induction jobs generalizing s with
    | nil =>
      cases queue : e.queue s with
      | nil =>
        obtain ⟨_,rfl⟩ := (fit.idle queue).mp h
        exact .idle queue
      | cons =>
        obtain ⟨_,_,_,_,bad⟩ := (fit.head queue).mp h
        cases bad
    | cons j xs ih =>
      cases queue : e.queue s with
      | nil => cases ((fit.idle queue).mp h).1
      | cons =>
        obtain ⟨u,tail,job,next,eq⟩ := (fit.head queue).mp h
        cases eq
        exact .next queue job (ih next)
  · intro h
    induction h with
    | idle empty => exact (fit.idle empty).mpr ⟨rfl,rfl⟩
    | next head job _ ih => exact (fit.head head).mpr ⟨_,_,job,ih,rfl⟩

theorem Fits.equivalent {ex : Flow.Expansion S Q R} (fit : l.Fits e (Flow.plain ex)) :
    Flow.VM.Trace ex (Flow.VM.start l.drain s) (Flow.VM.start (.done jobs) t) ↔
      Executes e s jobs t :=
  Flow.VM.execution_iff.trans (fit.exact.trans executes_iff.symm)

end Scheduler
end JsProof.Test262.QueueComposition
