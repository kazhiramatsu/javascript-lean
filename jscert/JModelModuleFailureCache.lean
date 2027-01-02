import Test262DynamicErrored
import FlowDynamicActiveRequest

/-!
One cache entry owns the top-level evaluation promise. The first
rejection can be temporarily unhandled. A later import subscribes to
that same settled promise without evaluating even an absent body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.FailureCache
open Test262 Test262.DynamicErrored
open DynamicActive (Batch)
open Flow (Runs)
open Flow.Linear (effect machine fetch)
open Async (Outcome)
abbrev Code := DynamicActiveComposition.Code Cache
abbrev Fault := DynamicErrored.Failure
variable {body : Option Fault} {cache next : Cache} {b d : Batch} {f : Fault} {r : Outcome}

def start (body : Option Fault) : Code Unit :=
  .read fun (c,b) =>
    match c.saved with
    | some _ => .done ()
    | none => fetch body fun f =>
        fetch (c.top.alloc.settle c.top.fresh f.outcome) fun e =>
          .write (⟨some f,e,c.evaluations+1⟩,b) (.done ())

theorem start_eq : effect (start body) (cache,b) =
    (enter body cache).map (fun c => ((),c,b)) := by
  rw [start,effect,enter]
  dsimp only
  cases cache.saved with
  | some => rfl
  | none =>
    cases body with
    | none => rfl
    | some f =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,fetch]
      cases cache.top.alloc.settle cache.top.fresh f.outcome <;> rfl

def broadcast : Code (Fault × Outcome) :=
  .read fun (c,b) => fetch c.saved fun f =>
    fetch (c.top.subscribe 0 ()) fun e =>
      match e.queue with
      | [((),r)] => .write ({c with top := {e with queue := []}},b) (.done (f,r))
      | _ => .blocked "expected a single reaction"

def publishStep (body : Option Fault) : Code (Fault × Outcome) :=
  (start body).bind fun _ => broadcast

theorem publish_eq : effect (publishStep body) (cache,b) =
    (publish body cache).map (fun a => (a.2,a.1,b)) := by
  rw [publishStep,Flow.Linear.sequence,start_eq,publish]
  cases enter body cache with
  | none => rfl
  | some c =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [broadcast,effect]
    dsimp only
    cases c.saved with
    | none => rfl
    | some f =>
      dsimp only [Option.bind_some,fetch]
      cases c.top.subscribe 0 () with
      | none => rfl
      | some e =>
        dsimp only [Option.bind_some,fetch]
        cases e.queue with
        | nil => rfl
        | cons item rest => cases item; cases rest <;> rfl

theorem publish_iff :
    Runs machine (publishStep body) (cache,b) (f,r) (next,d) ↔
      publish body cache = some (next,f,r) ∧ b = d := by
  rw [Flow.Linear.runs_iff,publish_eq]
  cases publish body cache with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩
  | some a =>
    obtain ⟨u,v,w⟩ := a
    exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
      fun ⟨eq,same⟩ => by cases eq; cases same; rfl⟩

theorem transient (f : Fault) (b : Batch) :
    ∃ c, Runs machine (start (some f)) ({},b) () (c,b) ∧ c.top.unhandled = [0] ∧
      Runs machine broadcast (c,b) (f,f.outcome) (cached f,b) ∧
      (cached f).top.unhandled = [] := by
  obtain ⟨c,first,unhandled,issued⟩ := first_rejection f
  have h : Runs machine (start (some f)) ({},b) () (c,b) := by
    rw [Flow.Linear.runs_iff,start_eq,first]; rfl
  have ran := Flow.Linear.runs_iff.mp
    (publish_iff.mpr ⟨issued,(rfl : b = b)⟩)
  rw [publishStep,Flow.Linear.sequence,Flow.Linear.runs_iff.mp h] at ran
  exact ⟨c,h,unhandled,Flow.Linear.runs_iff.mpr ran,rfl⟩

theorem reuse (f : Fault) (body : Option Fault) (b : Batch) :
    Runs machine (publishStep body) (cached f,b) (f,f.outcome) (cached f,b) :=
  publish_iff.mpr ⟨(unchanged f body).1,rfl⟩

end JsProof.JSCert.Registered.FailureCache
