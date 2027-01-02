import FlowLinear
import Test262ModuleSyncReady

/-!
Inspect the phases in depth-first request order, skipping seen or
already completed dependencies. A blocked dependency yields a negative
answer. Exhausted fuel or a failed lookup cannot supply that answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SyncCheck
open Test262 Test262.ModuleSync
open Flow.Linear (machine)
open Flow (Runs)

variable {g : Inputs} {name : String} {seen todo : List String} {b : Bool} {n : Nat}

def scan : Nat → List String → List String → Flow.Linear.Code Inputs Bool
  | 0,_,_ => .blocked "phase search exhausted"
  | _+1,_,[] => .done true
  | n+1,seen,x::xs => .read fun g =>
    match ModuleSync.inspect g seen x with
    | none => .blocked "unknown deferred dependency"
    | some .skip => scan n seen xs
    | some .block => .done false
    | some (.inspect children) => scan n (x::seen) (children ++ xs)

theorem scan_iff :
    Runs machine (scan n seen todo) g b g ↔ search g n seen todo = some b := by
  induction n generalizing seen todo with
  | zero => constructor <;> intro h <;> cases h
  | succ n ih =>
    cases todo with
    | nil => simp [scan,search,Runs.done_iff]
    | cons x xs =>
      rw [scan,Runs.read_iff,search]
      cases ModuleSync.inspect g seen x with
      | none => constructor <;> intro h <;> cases h
      | some d =>
        cases d with
        | skip | inspect => exact ih
        | block => simp [Runs.done_iff]

def Answer (g : Inputs) (seen todo : List String) (b : Bool) :=
  ∃ n, Runs machine (scan n seen todo) g b g

theorem answer_iff : Answer g seen todo b ↔ Checks g seen todo b := by
  constructor
  · rintro ⟨_,run⟩; exact searched (scan_iff.mp run)
  · intro h
    induction h with
    | done => exact ⟨1,.done⟩
    | blocked head => exact ⟨1,scan_iff.mpr (by rw [search,head])⟩
    | skip head _ ih | visit head _ ih =>
      obtain ⟨n,run⟩ := ih
      exact ⟨n+1,scan_iff.mpr (by rw [search,head]; exact scan_iff.mp run)⟩

theorem unique {c} (a : Answer g seen todo b) (h : Answer g seen todo c) : b = c :=
  (answer_iff.mp a).unique (answer_iff.mp h)

def Available (g : Inputs) (name : String) (b : Bool) :=
  Runs machine (scan (Modules.loadBudget g.db) [] [name]) g b g

theorem budget_iff : Available g name b ↔ ModuleSync.ready g name = some b := scan_iff

variable {W A Q R : Type} {sys : Flow.System W Q R} {s t : W}
  {body : W → Except Runtime.Error A × W} {v : Except Runtime.Error A}

def demand (g : Inputs) (name : String) (body : W → Except Runtime.Error A × W) :
    Flow.Plan W Q R (Except Runtime.Error A) :=
  match ModuleSync.ready g name with
  | none => .blocked "incomplete module phase check"
  | some false => .done (.error .typeError)
  | some true => .action (fun s => some (body s)) "failed deferred evaluation"

theorem demand_iff :
    Runs sys (demand g name body) s v t ↔ ModuleSync.demand g name body s = some (v,t) := by
  rw [demand,ModuleSync.demand]
  cases ModuleSync.ready g name with
  | none => constructor <;> intro h <;> cases h
  | some b =>
    cases b with
    | false =>
      change Runs sys (.done (.error .typeError)) s v t ↔ some (.error .typeError,s) = some (v,t)
      rw [Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
    | true => exact Runs.action_iff

theorem untouched (bad : Available g name false) (body : W → Except Runtime.Error A × W)
    (sys : Flow.System W Q R) (s : W) :
    Runs sys (demand g name body) s (.error .typeError) s :=
  demand_iff.mpr (ModuleSync.untouched (budget_iff.mp bad) body s)

theorem necessary (bad : ∀ {W A : Type} (body : W → Except Runtime.Error A × W) s,
    ModuleSync.demand g name body s = some (.error .typeError,s)) : Available g name false := by
  have witness := bad (fun _ : Unit => (.ok (),())) ()
  rw [ModuleSync.demand] at witness
  apply budget_iff.mpr
  cases h : ModuleSync.ready g name with
  | none => rw [h] at witness; cases witness
  | some b =>
    rw [h] at witness
    cases b with
    | false => rfl
    | true => cases witness

end JsProof.JSCert.Registered.SyncCheck
