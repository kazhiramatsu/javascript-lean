import JModelModuleSyncCheck
import Test262ModuleCoordination

/-!
Queue suspended dependencies once, in first-visit order. A failed lookup
or an exhausted search is distinct from an empty frontier. Blocking is
checked at the VM's actual search budget and leaves every client state
intact, even when the requested evaluation would have had effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Frontier
open Test262 Test262.ModuleSync
open Flow.Linear (machine Code effect)
open Flow (Runs)
variable {g : Inputs} {seen todo out : List String} {name : String}

def scan : Nat → List String → List String → Code Inputs (List String)
  | 0,_,_ => .blocked "frontier search exhausted"
  | _+1,_,[] => .done []
  | n+1,seen,x::xs => .read fun g =>
    match ModuleSync.inspect g seen x with
    | none => .blocked "unknown dependency"
    | some .skip => scan n seen xs
    | some .block => (scan n (x::seen) xs).bind fun rest => .done (x::rest)
    | some (.inspect more) => scan n (x::seen) (more ++ xs)

theorem effect_eq (n : Nat) : effect (scan n seen todo) g =
    (ModuleFrontier.walk g n seen todo).map (fun xs => (xs,g)) := by
  induction n generalizing seen todo with
  | zero => rfl
  | succ n ih =>
    cases todo with
    | nil => rfl
    | cons x xs =>
      rw [scan,effect,ModuleFrontier.walk]
      cases ModuleSync.inspect g seen x with
      | none => rfl
      | some d =>
        cases d with
        | skip | inspect => exact ih
        | block =>
          rw [Flow.Linear.sequence,ih]
          cases ModuleFrontier.walk _ _ _ _ <;> rfl

def Collected (g : Inputs) (seen todo out : List String) :=
  ∃ n, Runs machine (scan n seen todo) g out g

theorem complete_iff : Collected g seen todo out ↔ ∃ n, ModuleFrontier.walk g n seen todo = some out := by
  apply exists_congr
  intro n
  rw [Flow.Linear.runs_iff,effect_eq]
  cases ModuleFrontier.walk _ _ _ _ <;> simp

theorem collected_iff : Collected g seen todo out ↔ ModuleFrontier.Gathers g seen todo out := by
  rw [complete_iff]
  constructor
  · rintro ⟨_,run⟩; exact ModuleFrontier.walked run
  · intro h
    induction h with
    | done => exact ⟨1,rfl⟩
    | skip atHead _ ih | visit atHead _ ih | retain atHead _ ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+1,by simp only [ModuleFrontier.walk,atHead,h,Option.map_some]⟩

theorem unique {other} (a : Collected g seen todo out) (b : Collected g seen todo other) :
    out = other := (collected_iff.mp a).unique (collected_iff.mp b)

theorem blocked_iff :
    SyncCheck.Available g name false ↔ ModuleCoordination.Blocked g name := by
  constructor
  · intro h; exact ModuleCoordination.blocked (SyncCheck.budget_iff.mp h)
  · intro h; exact SyncCheck.necessary h.noWrite

end JsProof.JSCert.Registered.Frontier
