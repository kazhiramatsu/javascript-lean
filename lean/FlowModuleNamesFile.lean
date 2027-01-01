import FlowModuleNamesTerm
import FlowModulePrograms
import Test262ModuleNamesPass

/-!
Copying a global captures the value read at the time of the assignment.
By contrast, a namespace reads the current target on each use. A
comparison evaluates both terms before recording a successful check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleNamesComposition
open ModuleNames (World Term Action Assertion)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

def test (db : Modules.Table) (owner : String) : Assertion → Code Bool
  | .same equal l r =>
    (eval db owner l).bind fun
      | .error _ => .blocked "left operand"
      | .ok left =>
        (eval db owner r).bind fun
          | .error _ => .blocked "right operand"
          | .ok right => .done (left.same right == equal)
  | .throws expected t =>
    (eval db owner t).bind fun
      | .ok _ => .done false
      | .error actual => .done (actual == expected)

def write (owner key x : String) : Code Unit :=
  (value owner x).bind fun
    | .error _ => .blocked "expected global value"
    | .ok v => record fun s => {s with properties := (key,v) :: s.properties}

def command (db : Modules.Table) (owner : String) : Action → Code Unit
  | .core c => ModuleLocals.core locals db owner c
  | .assignGlobal key x => write owner key x
  | .observe a =>
    (test db owner a).bind fun ok => insist ok (record fun s => {s with checks := s.checks + 1})

theorem test_eq (db : Modules.Table) (owner : String) (a : Assertion) (s : World) :
    effect (test db owner a) s = (ModuleNames.test db owner s a).map (fun b => (b,s)) := by
  cases a with
  | same equal l r =>
    rw [test,Flow.Linear.sequence,eval_eq,ModuleNames.test]
    cases ModuleNames.eval db s owner l with
    | none => rfl
    | some out => cases out with
      | error => rfl
      | ok left =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.sequence,eval_eq]
        rcases ModuleNames.eval db s owner r with _|(_|_) <;> rfl
  | throws expected t =>
    rw [test,Flow.Linear.sequence,eval_eq,ModuleNames.test]
    rcases ModuleNames.eval db s owner t with _|(_|_) <;> rfl

theorem write_eq (owner key x : String) (s : World) :
    effect (write owner key x) s = (ModuleNames.write s owner key x).map (Prod.mk ()) := by
  rw [write,Flow.Linear.sequence,value_eq,ModuleNames.write,ModuleNames.value]
  rcases ModuleLive.get s.locals ⟨owner,x⟩ with _|(_|_) <;> rfl

theorem command_eq (db : Modules.Table) (owner : String) (a : Action) (s : World) :
    effect (command db owner a) s = (ModuleNames.step db owner s a).map (Prod.mk ()) := by
  cases a with
  | core c =>
    rw [command,ModuleLocals.core_eq,ModuleNames.step]
    change Option.map _ (ModuleLive.step db owner s.locals c) = _
    cases ModuleLive.step db owner s.locals c <;> rfl
  | assignGlobal => exact write_eq _ _ _ _
  | observe a =>
    rw [command,Flow.Linear.sequence,test_eq,ModuleNames.step]
    rcases ModuleNames.test db owner s a with _|(_|_) <;> rfl

def actions : ModulePrograms.Actions ModuleNames.model :=
  ⟨command,ModuleLocals.exact_step (command_eq _ _ _ _)⟩

def Pass (files : List Modules.File) : Prop :=
  ∃ entry rest us last, files = entry :: rest ∧ ModuleNames.Parse.graph files = some us ∧
    ModulePrograms.Evaluated actions us entry.name last ∧ 0 < last.checks

variable {files : List Modules.File}

theorem pass_iff : Pass files ↔ ModuleNames.Pass files :=
  ⟨fun ⟨_,_,_,_,eq,read,run,checks⟩ =>
     ⟨_,_,_,_,eq,read,(ModulePrograms.evaluated_iff actions).mp run,checks⟩,
   fun ⟨_,_,_,_,eq,read,run,checks⟩ =>
     ⟨_,_,_,_,eq,read,(ModulePrograms.evaluated_iff actions).mpr run,checks⟩⟩

theorem sound (ok : ModuleNames.check files = true) : Pass files :=
  pass_iff.mpr (ModuleNames.sound ok)

theorem captured {s t : World} {owner key x : String}
    (run : Runs machine (write owner key x) s () t) :
    ∃ v, ModuleLive.get s.locals ⟨owner,x⟩ = some (.value v) ∧
      ModuleNames.lookup key t.properties = v ∧ t.locals = s.locals ∧ t.checks = s.checks ∧
      ∀ k, k ≠ key → ModuleNames.lookup k t.properties = ModuleNames.lookup k s.properties :=
  ModuleNames.write_value ((ModuleLocals.exact_step (write_eq owner key x s)).mp run)

theorem captured_then_live {s t : World} {owner x propertyName exportedBy key : String}
    {target : ModuleLive.Location} {old : ModuleLive.V} {db : Modules.Table}
    (run : Runs machine (write owner propertyName x) s () t)
    (find : ModuleLive.get s.locals ⟨owner,x⟩ = some (.value old))
    (resolve : ModuleLive.lookup db exportedBy key = some (.found target))
    (cell : ModuleLive.slot target s.locals = some (.direct true (some old)))
    (next : ModuleLive.V) :
    ∃ u, Runs machine (locals.lift id (ModuleLiveComposition.assign target next)) t (.value next) u ∧
      Runs machine (eval db owner (.global propertyName)) u (.ok old) u ∧
      Runs machine (access db exportedBy key .get) u (.ok next) u := by
  obtain ⟨v,read,snapshot,same,_⟩ := captured run
  have val := Option.some.inj (find.symm.trans read)
  cases val
  rw [← same] at cell
  obtain ⟨after,_,written,visible⟩ := ModuleLiveComposition.changes_visible resolve cell next
  refine ⟨{t with locals := after},(Flow.Linear.lift_iff locals).mpr ⟨written,rfl⟩,?_,?_⟩
  · rw [Flow.Linear.runs_iff,eval,effect]
    dsimp only
    rw [snapshot]
    rfl
  · rw [access,Flow.Linear.runs_iff,Flow.Linear.lift_eq]
    change Option.map _ (effect (ModuleLiveComposition.exported db exportedBy key) after) = _
    rw [Flow.Linear.runs_iff.mp visible]
    rfl

end JsProof.Test262.ModuleNamesComposition
