import FlowAsyncPromiseOrderClient
import FlowLinearLaunchCheck

/-!
Route registered callbacks through the actual listener table. Record the
sequence before and after each callback and preserve the others' entries.
Input and mixed clients can replace the handler of a selected listener.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseOrderComposition
open AsyncPromiseOrder
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist)


def element (s : State) (cap : Pair) (g : Group) (i : Nat) (r : Outcome) : Small Unit :=
  .read fun _ => insist (i < g.count && (PromiseMethod.lookup i (s.rows g)).isNone) <|
    (PromiseNative.complete g (propose g (s.rows g) r)).bind fun _ =>
      PromiseNative.attempt cap Async.unitResult

theorem element_eq (s : State) (cap : Pair) (g : Group) (i : Nat) (r : Outcome) :
    Flow.Linear.store (element s cap g i r) s.world = AsyncPromiseOrder.element s cap g i r := by
  rw [element,Flow.Linear.store_read,AsyncPromiseOrder.element]
  cases (decide (i < g.count) && (PromiseMethod.lookup i (s.rows g)).isNone) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.store_then,PromiseNative.complete_eq]
    cases complete g s.world (propose g (s.rows g) r) with
    | none => rfl
    | some w => exact PromiseNative.attempt_eq cap Async.unitResult w

abbrev Callback := State → Listener → Outcome → Small Unit
abbrev Response := State → Listener → Outcome → Option World

def Matches (code : Callback) (reply : Response) :=
  ∀ s l r, Flow.Linear.store (code s l r) s.world = reply s l r

def respond : Callback := fun s l r =>
  match l.route with
  | .client link => client s l.cap r link
  | .element g i => element s l.cap g i r

theorem respond_eq : Matches respond AsyncPromiseOrder.respond := by
  intro s l r
  rw [respond,AsyncPromiseOrder.respond]
  cases l.route with
  | client link => exact client_eq s l.cap r link
  | element g i => exact element_eq s l.cap g i r

def dispatch (code : Callback) (j : Job) : Code Unit :=
  .read fun s => fetch (decode s j) fun l =>
    (lift (code s l j.2)).bind fun _ => .read fun t =>
      .write (s.advance l j.2 t.world) (.done ())

def run (reply : Response) (s : State) (j : Job) : Option State := do
  let l ← decode s j
  let w ← reply s l j.2
  return s.advance l j.2 w

theorem dispatch_eq {code : Callback} {reply : Response} (law : Matches code reply)
    (j : Job) (s : State) :
    Flow.Linear.store (dispatch code j) s = run reply s j := by
  rw [dispatch,Flow.Linear.store_read,run]
  cases decode s j with
  | none => rfl
  | some l =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.store_then,lift_store,law]
    cases reply s l j.2 <;> rfl

def schedule (code : Callback) (reply : Response) (law : Matches code reply) :
    LinearJobs.Processor State Job where
  fifo := ⟨fun s => s.world.tasks.queue,pop,run reply⟩
  handle := dispatch code
  job j s t := by
    rw [← Flow.Linear.runs_iff,Flow.Linear.store_iff,dispatch_eq law]

def processor := schedule respond AsyncPromiseOrder.respond respond_eq

theorem step_iff {j : Job} {s t : State} :
    Flow.Runs machine (dispatch respond j) s () t ↔ handle s j = some t := by
  rw [Flow.Linear.store_iff,dispatch_eq respond_eq]
  exact Iff.rfl

end JsProof.Test262.AsyncPromiseOrderComposition
