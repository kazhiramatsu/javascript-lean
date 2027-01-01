import FlowLinear
import Test262ModuleSyncReady

/-!
Inspect the dependency graph before entering any synchronous body.
A deferred node encountered again in the same search is skipped.
A node running on an outer stack blocks the request. Only a completed
search can supply a decision, and it cannot modify the caller's state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleReadyComposition
open ModuleSync (Inputs Checks inspect)
open Flow.Linear (Code machine effect expansion fetch)
open Flow (Runs)

variable {S : Type} {g : Inputs} {seen todo : List String} {b : Bool}

def inspectAll (g : Inputs) : Nat → List String → List String → Code S Bool
  | 0,_,_ => .blocked "incomplete readiness search"
  | _+1,_,[] => .done true
  | n+1,seen,x::xs => .read fun _ => fetch (inspect g seen x) fun
    | .skip => inspectAll g n seen xs
    | .block => .done false
    | .inspect deps => inspectAll g n (x::seen) (deps ++ xs)

theorem inspect_eq (g n seen todo) (s : S) :
    effect (inspectAll g n seen todo) s =
      (ModuleSync.search g n seen todo).map (fun out => (out,s)) := by
  induction n generalizing seen todo with
  | zero => rfl
  | succ n ih =>
    cases todo with
    | nil => rfl
    | cons x xs =>
      rw [inspectAll,effect,ModuleSync.search]
      rcases inspect g seen x with _|_|_|⟨deps⟩
      · rfl
      · exact ih _ _
      · rfl
      · exact ih _ _

theorem inspect_iff (s : S) (n : Nat) :
    Runs machine (inspectAll g n seen todo) s b s ↔ ModuleSync.search g n seen todo = some b := by
  rw [Flow.Linear.runs_iff,inspect_eq]
  cases ModuleSync.search _ _ _ _ <;> constructor <;> intro h <;> cases h <;> rfl

theorem checked (s : S) :
    (∃ n, Flow.VM.Trace expansion (Flow.VM.start (inspectAll g n seen todo) s)
      (Flow.VM.start (.done b) s)) ↔ Checks g seen todo b := by
  constructor
  · rintro ⟨n,trace⟩
    exact ModuleSync.searched ((inspect_iff s n).mp (Flow.VM.execution_iff.mp trace))
  · intro checks
    suffices ∃ n, ModuleSync.search g n seen todo = some b by
      obtain ⟨n,h⟩ := this
      exact ⟨n,Flow.VM.execution_iff.mpr ((inspect_iff s n).mpr h)⟩
    induction checks with
    | done => exact ⟨1,rfl⟩
    | blocked hit => exact ⟨1,by rw [ModuleSync.search,hit]⟩
    | skip hit _ ih | visit hit _ ih =>
      obtain ⟨n,finish⟩ := ih
      exact ⟨n+1,by rw [ModuleSync.search,hit]; exact finish⟩

def ready (g : Inputs) (x : String) : Code S Bool :=
  inspectAll g (Modules.loadBudget g.db) [] [x]

theorem ready_eq (g x) (s : S) :
    effect (ready g x) s = (ModuleSync.ready g x).map (fun out => (out,s)) :=
  inspect_eq _ _ _ _ _

end JsProof.Test262.ModuleReadyComposition
