import FlowModuleMetaEffect
import FlowModulePrograms
import Test262ModuleMetaPass

/-!
Conditional effects run only on extensible metadata. A skipped block
still keeps the state from retrieving import.meta. The file contract
retains the original syntax or checked script-violation requirement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleMetaComposition
open ModuleMeta (World Action)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

def body (owner : String) := Flow.Series.compile (perform owner)

def command (owner : String) : Action → Code Unit
  | .link _ => .done ()
  | .function name returns =>
    record fun s => {s with functions := (⟨owner,name⟩,returns) :: s.functions}
  | .perform op => perform owner op
  | .whenExtensible xs =>
    (eval owner (.inspect .extensible)).bind fun
      | .primitive (.flag true) => body owner xs
      | .primitive (.flag false) => .done ()
      | _ => .blocked "expected Boolean"

theorem body_eq (owner : String) (xs : List ModuleMeta.Effect) (s : World) :
    effect (body owner xs) s = (xs.foldlM (ModuleMeta.perform owner) s).map (Prod.mk ()) := by
  unfold body
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.Series.compile,Flow.Linear.sequence,perform_eq,List.foldlM_cons]
    cases ModuleMeta.perform owner s x with
    | none => rfl
    | some t => exact ih t

theorem body_append {owner : String} {xs ys : List ModuleMeta.Effect} {s t : World} :
    Runs machine (body owner (xs ++ ys)) s () t ↔
    ∃ mid, Runs machine (body owner xs) s () mid ∧ Runs machine (body owner ys) mid () t :=
  Flow.Series.append

theorem command_eq (db : Modules.Table) (owner : String) (a : Action) (s : World) :
    effect (command owner a) s = (ModuleMeta.step db owner s a).map (Prod.mk ()) := by
  cases a with
  | link | function => rfl
  | perform => exact perform_eq _ _ _
  | whenExtensible xs =>
    rw [command,Flow.Linear.sequence,eval_eq,ModuleMeta.step]
    rcases ModuleMeta.eval s owner (.inspect .extensible) with _|⟨v,t⟩
    · rfl
    · cases v with
      | primitive d =>
        cases d with
        | flag b => cases b with
          | true => exact body_eq owner xs t
          | false => rfl
        | _ => rfl
      | _ => rfl

def actions : ModulePrograms.Actions ModuleMeta.model where
  plan _ := command
  runs := by
    intro db owner s a t
    exact ModuleLocals.exact_step (command_eq db owner a s)

def Pass (files : List Modules.File) : Prop :=
  ∃ entry rest us last, files = entry :: rest ∧ ModuleMeta.Parse.graph files = some us ∧
    ModuleMeta.relevant us = true ∧ ModulePrograms.Evaluated actions us entry.name last

variable {files : List Modules.File}

theorem pass_iff : Pass files ↔ ModuleMeta.Pass files :=
  ⟨fun ⟨_,_,_,_,eq,read,used,run⟩ =>
     ⟨_,_,_,_,eq,read,used,(ModulePrograms.evaluated_iff actions).mp run⟩,
   fun ⟨_,_,_,_,eq,read,used,run⟩ =>
     ⟨_,_,_,_,eq,read,used,(ModulePrograms.evaluated_iff actions).mpr run⟩⟩

theorem sound (ok : ModuleMeta.check files = true) : Pass files :=
  pass_iff.mpr (ModuleMeta.sound ok)

theorem skipped {owner : String} {s t : World}
    (closed : Runs machine (eval owner (.inspect .extensible)) s (.primitive (.flag false)) t)
    (xs : List ModuleMeta.Effect) : Runs machine (command owner (.whenExtensible xs)) s () t := by
  rw [command,Flow.Runs.bind_iff]
  exact ⟨_,t,closed,.done⟩

end JsProof.Test262.ModuleMetaComposition
