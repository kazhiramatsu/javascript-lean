import FlowModuleNamespaceLoop
import FlowModuleNamespaceSuper
import FlowModulePrograms

/-!
Use the core module component for binding actions. Saving a namespace
observation never creates an alias to a mutable descriptor. Increment
the check count only after a true verdict.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleNamespaceComposition
open ModuleNamespace (World Item Term Action Assertion)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

def collect (owner x : String) (items : List String) : Code Unit :=
  let loc := Modules.Binding.mk owner x
  (ModuleLocals.initializeSlot locals loc ModuleLive.undef).bind fun _ =>
    record fun s => {s with saved := (loc,.keys (items.map ModuleNamespace.Key.name)) :: s.saved}

def command (db : Modules.Table) (owner : String) : Action → Code Unit
  | .core cmd => ModuleLocals.core locals db owner cmd
  | .collection x items => collect owner x items
  | .forKeys sequence body =>
    (query fun s => ModuleNamespace.resolveKeys s owner sequence).bind fun keys =>
      enumerate db owner keys body
  | .retry x start extra p e => retry db owner x start extra p e
  | .base x receiver setter => install owner x (.base ⟨⟨owner,x⟩,receiver,setter⟩)
  | .derived x parent key rhs => extend owner x parent key rhs
  | .construct x expected => newExpression db owner x expected
  | .save _ x rhs =>
    (evaluate db owner rhs).bind fun
      | .ok v => commit fun s => ModuleNamespace.store s owner x v
      | .error _ => .blocked "failed snapshot"
  | .observe check =>
    (verdict db owner check).bind fun ok =>
      insist ok (record fun s => {s with checks := s.checks + 1})
  | .perform x =>
    (evaluate db owner x).bind fun
      | .ok _ => .done ()
      | .error _ => .blocked "unexpected exception"

theorem collect_eq (owner x : String) (items : List String) (s : World) :
    effect (collect owner x items) s =
      (ModuleNamespace.initializeCollection s owner x items).map (Prod.mk ()) := by
  unfold collect ModuleNamespace.initializeCollection
  dsimp only
  rw [Flow.Linear.sequence,ModuleLocals.initialize_eq]
  change (Option.map _ (ModuleLive.initializeValue s.locals ⟨owner,x⟩ ModuleLive.undef) >>= _) = _
  cases ModuleLive.initializeValue s.locals ⟨owner,x⟩ ModuleLive.undef <;> rfl

theorem command_eq (db : Modules.Table) (owner : String) (a : Action) (s : World) :
    effect (command db owner a) s = (ModuleNamespace.step db owner s a).map (Prod.mk ()) := by
  cases a with
  | core c =>
    rw [command,ModuleLocals.core_eq,ModuleNamespace.step]
    change Option.map _ (ModuleLive.step db owner s.locals c) = _
    cases ModuleLive.step db owner s.locals c <;> rfl
  | collection => exact collect_eq _ _ _ _
  | forKeys sequence body =>
    rw [command,after_query,ModuleNamespace.step]
    cases ModuleNamespace.resolveKeys s owner sequence with
    | none => rfl
    | some keys => exact enumerate_eq db owner keys body s
  | retry => exact retry_eq _ _ _ _ _ _ _ _
  | base => exact install_eq _ _ _ _
  | derived => exact extend_eq _ _ _ _ _ _
  | construct => exact new_eq _ _ _ _ _
  | save _ x rhs =>
    rw [command,Flow.Linear.sequence,evaluate_eq,ModuleNamespace.step]
    cases ModuleNamespace.evaluate db s owner rhs with
    | none => rfl
    | some out =>
      cases out with
      | error => rfl
      | ok v => exact commit_eq (fun s => ModuleNamespace.store s owner x v) s
  | observe check =>
    rw [command,Flow.Linear.sequence,verdict_eq,ModuleNamespace.step]
    rcases ModuleNamespace.verdict db s owner check with _|(_|_) <;> rfl
  | perform x =>
    rw [command,Flow.Linear.sequence,evaluate_eq,ModuleNamespace.step]
    rcases ModuleNamespace.evaluate db s owner x with _|(_|_) <;> rfl

variable {db : Modules.Table} {owner : String} {s t : World}

theorem command_iff {a : Action} :
    Runs machine (command db owner a) s () t ↔ ModuleNamespace.step db owner s a = some t :=
  ModuleLocals.exact_step (command_eq db owner a s)

def actions : ModulePrograms.Actions ModuleNamespace.model := ⟨command,command_iff⟩

theorem verified {check : Assertion}
    (run : Runs machine (command db owner (.observe check)) s () t) :
    Runs machine (verdict db owner check) s true s ∧ t.locals = s.locals ∧
    t.saved = s.saved ∧ t.checks = s.checks + 1 := by
  obtain ⟨done,rest⟩ := ModuleNamespace.verified (command_iff.mp run)
  refine ⟨?_,rest⟩
  rw [Flow.Linear.runs_iff,verdict_eq,done]
  rfl

theorem snapshot {declare : Bool} {x : String} {rhs : Term}
    (run : Runs machine (command db owner (.save declare x rhs)) s () t) :
    ∃ v, Runs machine (evaluate db owner rhs) s (.ok v) s ∧ t.locals = s.locals ∧
      ModuleNamespace.localValue t owner x = ModuleNamespace.yes v := by
  have step := command_iff.mp run
  rw [ModuleNamespace.step] at step
  obtain ⟨out,read,save⟩ := Objects.Assign.bind_some_iff.mp step
  cases out with
  | error => cases save
  | ok v =>
    refine ⟨v,?_,ModuleNamespace.snapshot save⟩
    rw [Flow.Linear.runs_iff,evaluate_eq,read]
    rfl

end JsProof.Test262.ModuleNamespaceComposition
