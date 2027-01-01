import FlowModuleBindingsCore
import FlowModulePrograms
import Test262ModuleBindings

/-!
A complete linked execution must account for all events and property
writes. The raw variant retains its separate no-harness byte check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleBindingsComposition
open ModuleBindings (World Action)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

def command (db : Modules.Table) (m : String) : Action → Code Unit
  | .core cmd => core db m cmd
  | .log x => allocate ⟨m,x⟩
  | .capture x _ a => capture m x a
  | .read x i d => read ⟨m,x⟩ i d
  | .inspect x =>
    (typeOf ⟨m,x⟩).bind fun
      | .raised _ => .blocked "abrupt typeof"
      | .value _ => .done ()
  | .again x =>
    let k := Modules.Binding.mk m x
    .read fun s =>
      insist (decide (ModuleLive.slot k s.env = some (.direct true (some ModuleLive.undef)))) <|
        .write {s with events := .repeated k :: s.events} (.done ())
  | .ownKey x =>
    (ModuleLocals.core locals db m (Action.ownKey x).project).bind fun _ =>
      record fun s => {s with events := .membership x :: s.events}
  | .callable x flavor =>
    let k := Modules.Binding.mk m x
    (expect (ModuleLocals.read locals k) (.value (.callable k x flavor.body))).bind fun _ =>
      record fun s => {s with events := .declare k flavor :: s.events}
  | .field x name v => attach ⟨m,x⟩ name v

theorem command_eq (db : Modules.Table) (m : String) (a : Action) (s : World) :
    effect (command db m a) s = (ModuleBindings.step db m s a).map (Prod.mk ()) := by
  cases a with
  | core => exact core_eq _ _ _ _
  | log => exact allocate_eq _ _
  | capture => exact capture_eq _ _ _ _
  | read => exact read_eq _ _ _ _
  | inspect x =>
    rw [command,Flow.Linear.sequence,typeOf_eq,ModuleBindings.step]
    rcases ModuleBindings.typeOf s ⟨m,x⟩ with _|(_|_) <;> rfl
  | again x =>
    rw [command,ModuleBindings.step]
    dsimp only
    rw [effect]
    cases decide (ModuleLive.slot ⟨m,x⟩ s.env = some (.direct true (some ModuleLive.undef))) <;> rfl
  | ownKey x =>
    rw [command,Flow.Linear.sequence,ModuleLocals.core_eq,ModuleBindings.step]
    change (Option.map _ (ModuleLive.step db m s.env (Action.ownKey x).project) >>= _) = _
    cases ModuleLive.step db m s.env (Action.ownKey x).project <;> rfl
  | callable x flavor =>
    rw [command,ModuleBindings.step]
    dsimp only
    rw [expect_eq (ModuleLocals.read_eq locals _ s)]
    let k := Modules.Binding.mk m x
    change (guard (decide (ModuleLive.get s.env k = some (.value (.callable k x flavor.body)))) >>=
      _) = _
    cases decide (ModuleLive.get s.env k = some (.value (.callable k x flavor.body))) <;> rfl
  | field => exact attach_eq _ _ _ _

theorem command_iff {db : Modules.Table} {m : String} {s t : World} {a : Action} :
    Runs machine (command db m a) s () t ↔ ModuleBindings.step db m s a = some t :=
  ModuleLocals.exact_step (command_eq db m a s)

def actions : ModulePrograms.Actions ModuleBindings.model := ⟨command,command_iff⟩

def Pass (files : List Modules.File) : Prop :=
  ∃ root tail ps s, files = root :: tail ∧ ModuleBindings.Read.graph files = some ps ∧
    ModulePrograms.Evaluated actions ps root.name s

def RawPass (files : List Modules.File) : Prop :=
  Pass files ∧ ∃ file rest, files = [file] ∧ bytes file.source = '#'::'!'::'\n'::rest ∧
    Runtime.Lex.Scanned false true rest []

variable {files : List Modules.File}

theorem pass_iff : Pass files ↔ ModuleBindings.Pass files :=
  ⟨fun ⟨_,_,_,_,eq,read,run⟩ => ⟨_,_,_,_,eq,read,(ModulePrograms.evaluated_iff actions).mp run⟩,
   fun ⟨_,_,_,_,eq,read,run⟩ => ⟨_,_,_,_,eq,read,(ModulePrograms.evaluated_iff actions).mpr run⟩⟩

theorem raw_iff : RawPass files ↔ ModuleBindings.RawPass files :=
  ⟨fun h => ⟨pass_iff.mp h.1,h.2⟩,fun h => ⟨pass_iff.mpr h.1,h.2⟩⟩

theorem sound (h : ModuleBindings.check files = true) : Pass files :=
  pass_iff.mpr (ModuleBindings.sound h)

theorem raw_sound (h : ModuleBindings.rawCheck files = true) : RawPass files :=
  raw_iff.mpr (ModuleBindings.raw_sound h)

theorem capture_requires_missing {s t : World} {m x a : String}
    (run : Runs machine (capture m x a) s () t) :
    ModuleLive.slot ⟨m,x⟩ s.env = none ∧ t.env = s.env ∧
      ∃ owner xs, s.address ⟨m,a⟩ = some owner ∧ s.array ⟨m,a⟩ = some xs ∧
        ModuleBindings.contents owner t.arrays = some (xs ++ ModuleBindings.pair) := by
  obtain ⟨missing,same,owner,xs,address,old,new,_⟩ :=
    ModuleBindings.captured ((ModuleLocals.exact_step (capture_eq m x a s)).mp run)
  exact ⟨ModuleBindings.absent missing,same,owner,xs,address,old,new⟩

end JsProof.Test262.ModuleBindingsComposition
