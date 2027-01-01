import FlowAsyncForWriteBody

/-! A matching direct iterator result can resume the loop exactly in the
    waiting stage. Keep the actual post-assignment store on both exits.
    Counter agreement precedes pulling the next item. A thrown value is
    converted to a fault and closes the suspended iterator instead. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncForWriteComposition
open AsyncForWrite (World Job Exit)
open Destructuring (State)
open Flow (Runs)

open AsyncForWrite (protocol wire)
open AsyncForBinding (fault)

open AsyncGenComposition in
def advance (d : State) : Exit → AsyncGenComposition.Action
  | .error e => choose (fault e) fun reason => close (some reason)
  | .ok () => .read fun c =>
    require (Destructuring.global d "iterCount" = some (.num (c.count+1))) <|
      .write {c with count := c.count+1} pull

open AsyncGenComposition in
theorem advance_exact (c : AsyncGen.World) (d : State) (r : Exit) :
    Exact (advance d r) c (AsyncForWrite.advance c d r) := by
  cases r with
  | error e =>
    rw [advance,AsyncForWrite.advance]
    exact Exact.choose _ fun _ => close_exact _
  | ok =>
    rw [advance,AsyncForWrite.advance]
    exact Exact.read (Exact.require _ (Exact.write pull_exact))

def perform (strict helpers : Bool) (p : AsyncForWrite.Program) (s : World) : Code Unit :=
  match s.stage with
  | .waiting =>
    assign s.start.data (iteration strict helpers p s.start.value) fun r d =>
      generator (protocol p s.start.value)
        {s with core := s.core.push .resume, stage := .written r d} (advance d r)
  | _ => .blocked "assignment already executed"

def resume (strict helpers : Bool) (p : AsyncForWrite.Program) (s : World)
    (id : Nat) (reply : Async.Outcome) :=
  select (guard (s.core.phase = .executing ∧ s.core.stream = .direct)) fun _ =>
    select (guard (reply = .fulfilled (.object id))) fun _ =>
      select (guard (s.core.result id = some ⟨wire s.start.value,false⟩)) fun _ =>
        perform strict helpers p s

theorem Installed.resume {m : System} (fit : Installed m) (strict helpers : Bool)
    (p : AsyncForWrite.Program) (s : World) (id : Nat) (reply : Async.Outcome) :
    Implements m (resume strict helpers p s id reply)
      (AsyncForWrite.resume strict helpers p s id reply) := by
  rw [AsyncForWriteComposition.resume,AsyncForWrite.resume]
  apply Implements.select
  intro _
  apply Implements.select
  intro _
  apply Implements.select
  intro _
  rw [perform]
  cases s.stage with
  | waiting =>
    apply fit.assign (iteration_exact _ _ _ _)
    intro r d
    exact fit.generator _ _ (advance_exact _ _ _)
  | _ => exact Implements.blocked

end JsProof.Test262.AsyncForWriteComposition
