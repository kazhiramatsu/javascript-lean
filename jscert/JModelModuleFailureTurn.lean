import JModelModuleFailureCache
import JModelModuleFailureChecks

/-!
One turn allocates an import promise, subscribes to the dependency's
cached evaluation, forwards its outcome to this import and checks the
rejection. The next turn can only start after this assertion settles.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.FailureTurn
open Test262 Test262.DynamicErrored
open FailureCache (Code Fault)
open DynamicActive (Batch)
open ModuleDynamic (returned)
open Flow (Runs)
open Flow.Linear (machine effect fetch insist)
open Async (Outcome)
open Values (Text)
variable {body : Option Fault} {path : Text} {early : Bool}

def reply (id : Nat) (r : Outcome) : Code Outcome :=
  .read fun (cache,b) => fetch (b.tasks.subscribe id ()) fun waiting =>
    fetch (waiting.settle id r) fun e =>
      match e.queue with
      | [((),out)] => .write (cache,{b with tasks := {e with queue := []}}) (.done out)
      | _ => .blocked "expected an import reaction"

theorem reply_eq (id : Nat) (r : Outcome) (c : Cache) (b : Batch) :
    effect (reply id r) (c,b) =
      (forwardToHelper b id r).map (fun a => (a.2,c,a.1)) := by
  rw [reply,effect,forwardToHelper]
  change _ = (do
    let e ← (b.tasks.subscribe id () >>= fun s => s.settle id r)
    let [((),out)] := e.queue | none
    pure ({b with tasks := {e with queue := []}},out)).map _
  dsimp only
  cases b.tasks.subscribe id () with
  | none => rfl
  | some waiting =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,fetch]
    cases waiting.settle id r with
    | none => rfl
    | some e =>
      dsimp only [Option.bind_some,fetch]
      cases e.queue with
      | nil => rfl
      | cons item rest => cases item; cases rest <;> rfl

def step (path : Text) (body : Option Fault) (early : Bool) : Code Unit :=
  (DynamicActiveComposition.capability (.literal path) false).bind fun id =>
    (FailureCache.publishStep body).bind fun (f,out) =>
      (reply id out).bind fun r =>
        (FailureChecks.test f.heap early r).bind fun report =>
          insist (decide (report.answer = returned)) (.done ())

def world (s : Session) := (s.cache,s.calls)

theorem step_eq (s : Session) :
    effect (step path body early) (world s) =
      (turn path body s early).map (fun next => ((),world next)) := by
  rw [world,step,Flow.Linear.sequence,DynamicActiveComposition.capability_eq,turn,
    DynamicActive.dispatched]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [Flow.Linear.sequence,FailureCache.publish_eq]
  cases publish body s.cache with
  | none => rfl
  | some a =>
    obtain ⟨c,f,out⟩ := a
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [Flow.Linear.sequence,reply_eq]
    cases forwardToHelper (DynamicActive.submit (.literal path) s.calls).2
        (DynamicActive.submit (.literal path) s.calls).1 out with
    | none => rfl
    | some pair =>
      obtain ⟨b,v⟩ := pair
      dsimp only [Option.map_some,Option.bind_some,Option.bind_eq_bind]
      rw [Flow.Linear.sequence,FailureChecks.test_eq]
      cases throwsAsync f.heap early v with
      | none => rfl
      | some rep =>
        dsimp only [Option.map_some,Option.bind_some,Option.bind_eq_bind,insist,guard]
        by_cases ok : rep.answer = returned
        · rw [ite_eq_left (decide_eq_true ok),ite_eq_left ok]; rfl
        · rw [ite_eq_right (fun h => ok (of_decide_eq_true h)),ite_eq_right ok]; rfl

theorem step_iff {s t : Session} :
    Runs machine (step path body early) (world s) () (world t) ↔
      turn path body s early = some t := by
  rw [Flow.Linear.runs_iff,step_eq]
  cases turn path body s early with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some next =>
    cases t; cases next
    exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

end JsProof.JSCert.Registered.FailureTurn
