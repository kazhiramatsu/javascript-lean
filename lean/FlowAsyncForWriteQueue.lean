import FlowAsyncForWriteResume
import FlowAsyncForWriteObserver

/-! The assignment and inspection reactions run on the same stack
    as the generator adapter jobs. Unsupported delegated-stream jobs
    stop at this profile boundary. Every job consumes the FIFO head. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncForWriteComposition
open AsyncForWrite (World Job Exit)
open Destructuring (State)
open Flow (Runs)

open AsyncForWrite (protocol)
variable {m : System} {strict helpers : Bool} {p : AsyncForWrite.Program}

def forward (p : AsyncForWrite.Program) (s : World) (j : Job) : Code Unit :=
  let q := protocol p s.start.value
  generator q s (AsyncGenComposition.job q j)

theorem Installed.forward (fit : Installed m) (p : AsyncForWrite.Program)
    (s : World) (j : Job) :
    Implements m (forward p s j) (AsyncForWrite.forward p s j) :=
  fit.generator _ s (AsyncGenComposition.job_exact _ j)

def handle (strict helpers : Bool) (p : AsyncForWrite.Program) (s : World) (j : Job) :
    Code Unit :=
  match j.1 with
  | .resume id (some _) => resume strict helpers p s id j.2
  | .inspect dest => inspect p s dest j.2
  | .unwrap .. | .resume _ none | .closed .. | .done .. => forward p s j
  | _ => .blocked "unsupported iteration job"

theorem Installed.handle (fit : Installed m) (s : World) (j : Job) :
    Implements m (handle strict helpers p s j)
      (AsyncForWrite.handle strict helpers p s j) := by
  obtain ⟨tag,out⟩ := j
  cases tag with
  | resume id item =>
    cases item with
    | none => exact fit.forward _ _ _
    | some => exact fit.resume _ _ _ _ _ _
  | inspect => exact fit.inspect _ _ _ _
  | unwrap | closed | done => exact fit.forward _ _ _
  | _ => exact Implements.blocked

def scheduler (strict helpers : Bool) (p : AsyncForWrite.Program) :
    QueueComposition.Scheduler World Job Request Response where
  signal := .drain
  pack := .drained
  unpack | .drained js => some js | _ => none
  reply _ := rfl
  handle j := .read fun s => handle strict helpers p s j

def expansion (strict helpers : Bool) (p : AsyncForWrite.Program) :
    Flow.Expansion World Request Response
  | .assign task => data.lift data.pack (BindingComposition.expansion task)
  | .generator q => (core q).lift (core q).pack (AsyncGenComposition.expansion q ())
  | .drain =>
    (scheduler strict helpers p).dispatch (AsyncForWrite.engine strict helpers p)

abbrev vm (strict helpers : Bool) (p : AsyncForWrite.Program) :=
  Flow.plain (expansion strict helpers p)

theorem installed (strict helpers : Bool) (p : AsyncForWrite.Program) :
    Installed (vm strict helpers p) :=
  ⟨⟨fun _ => rfl,fun _ _ => Iff.rfl⟩,fun _ => ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩⟩

theorem queue (strict helpers : Bool) (p : AsyncForWrite.Program) :
    (scheduler strict helpers p).Fits (AsyncForWrite.engine strict helpers p)
      (vm strict helpers p) :=
  ⟨fun _ => trivial,rfl,fun job s _ => Runs.read_iff.trans
    ((installed strict helpers p).handle s job)⟩

theorem drains_iff {s t : World} {history : List Job} :
    Runs (vm strict helpers p) (scheduler strict helpers p).drain s history t ↔
      Reactions.Runs (AsyncForWrite.engine strict helpers p) s history t :=
  (queue _ _ _).exact

end JsProof.Test262.AsyncForWriteComposition
