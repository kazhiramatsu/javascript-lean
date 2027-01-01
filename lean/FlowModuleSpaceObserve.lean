import FlowModuleSpaceTerm

/-!
A false assertion is a real observation. An unsupported operand does
not increment the counter and cannot masquerade as an observed failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleSpaceComposition
open ModuleImportSpace (Engine Reaction Report Request Goal Evidence observer)
open ModuleNamespace (Action Term Assertion World)
open ModuleLocals (query after_query query_eq record)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def judge (r : Request) : Assertion → Code World Bool
  | .throws e x =>
    (operand r x).bind fun
      | .error actual => .done (e == actual)
      | .ok _ => .done false
  | .same equal l rhs =>
    (operand r l).bind fun
      | .error _ => .blocked "left operand threw"
      | .ok left =>
        (operand r rhs).bind fun
          | .error _ => .blocked "right operand threw"
          | .ok right => fetch (ModuleNamespace.compare left right) fun same => .done (same == equal)

theorem judge_eq (r a s) : effect (judge r a) s =
    (ModuleImportSpace.judge r.db r.owner (ModuleImportSpace.strict r.goal) s a).map
      (fun v => (v,s)) := by
  cases a with
  | throws e x =>
    rw [judge,Flow.Linear.sequence,operand_eq,ModuleImportSpace.judge]
    rcases ModuleImportSpace.operand _ _ _ _ _ with _|(_|_) <;> rfl
  | same equal l rhs =>
    rw [judge,Flow.Linear.sequence,operand_eq,ModuleImportSpace.judge]
    cases ModuleImportSpace.operand _ _ _ _ l with
    | none => rfl
    | some v =>
      cases v with
      | error => rfl
      | ok left =>
        dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
        rw [Flow.Linear.sequence,operand_eq]
        rcases ModuleImportSpace.operand _ _ _ _ rhs with _|⟨e⟩|⟨right⟩
        · rfl
        · rfl
        · dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
          cases ModuleNamespace.compare left right <;> rfl

def step (r : Request) : Action → Code World Bool
  | .observe a =>
    (judge r a).bind fun ok => .read fun s => .write {s with checks := s.checks+1} (.done ok)
  | cmd => (ModuleNamespaceComposition.command r.db r.owner cmd).bind fun _ => .done true

theorem step_eq (r a s) : effect (step r a) s = (ModuleImportSpace.next r s a).map Prod.swap := by
  have fallback : effect ((ModuleNamespaceComposition.command r.db r.owner a).bind
      fun _ => .done true) s =
      (do let t ← ModuleNamespace.step r.db r.owner s a; pure (t,true)).map Prod.swap := by
    rw [Flow.Linear.sequence,ModuleNamespaceComposition.command_eq]
    cases ModuleNamespace.step _ _ _ _ <;> rfl
  cases a with
  | observe check =>
    rw [step,Flow.Linear.sequence,judge_eq,ModuleImportSpace.next]
    cases ModuleImportSpace.judge _ _ _ _ _ <;> rfl
  | _ => exact fallback

theorem observed {r a s b t} (run : Runs machine (step r (.observe a)) s b t) :
    Runs machine (judge r a) s b s ∧
      t = {s with checks := s.checks+1} := by
  rw [Flow.Linear.runs_iff,step,Flow.Linear.sequence,judge_eq] at run
  rw [Flow.Linear.runs_iff,judge_eq]
  cases h : ModuleImportSpace.judge _ _ _ _ _ with
  | none => rw [h] at run; cases run
  | some v =>
    rw [h] at run
    cases run
    exact ⟨rfl,rfl⟩

end JsProof.Test262.ModuleSpaceComposition
