import FlowModuleBindingsLog
import Test262ModuleBindingsRun

/-!
An explicitly absent name can satisfy only a matching reference error
check. Otherwise the core VM must run on genuine scalar operands. The
ordinary path preserves the private event log and increments the count
only for assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleBindingsComposition
open ModuleBindings (World Action)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleLive (Cmd)

def ordinary (db : Modules.Table) (m : String) (cmd : Cmd) : Code Unit :=
  .read fun s => insist (s.observes m cmd) <|
    (ModuleLocals.core locals db m cmd).bind fun _ =>
      record fun t => {t with checks := t.checks + ModuleBindings.score cmd}

def core (db : Modules.Table) (m : String) (cmd : Cmd) : Code Unit :=
  .read fun s =>
    if let .throws .reference (.read (.name x)) := cmd then
      if s.missing ⟨m,x⟩ then
        .write {s with events := .reference x :: s.events, checks := s.checks + 1} (.done ())
      else ordinary db m cmd
    else ordinary db m cmd

def regular (db : Modules.Table) (m : String) (s : World) (cmd : Cmd) : Option World := do
  guard (s.observes m cmd)
  let env ← ModuleLive.step db m s.env cmd
  return {s with env, checks := s.checks + ModuleBindings.score cmd}

theorem ordinary_eq (db : Modules.Table) (m : String) (s : World) (cmd : Cmd) :
    effect (ordinary db m cmd) s = (regular db m s cmd).map (Prod.mk ()) := by
  rw [ordinary,effect,regular]
  cases s.observes m cmd with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.sequence,ModuleLocals.core_eq]
    change (Option.map _ (ModuleLive.step db m s.env cmd) >>= _) = _
    have passed (k : Unit → Option World) : (guard (true = true) >>= k) = k () := rfl
    rw [passed]
    cases ModuleLive.step db m s.env cmd <;> rfl

theorem core_eq (db : Modules.Table) (m : String) (cmd : Cmd) (s : World) :
    effect (core db m cmd) s = (ModuleBindings.core db m s cmd).map (Prod.mk ()) := by
  cases cmd with
  | throws err op =>
    cases err with
    | reference =>
      cases op with
      | read expr =>
        cases expr with
        | name x =>
          rw [core,effect,ModuleBindings.core.eq_def]
          dsimp only
          cases s.missing ⟨m,x⟩ with
          | true => rfl
          | false => exact ordinary_eq db m s _
        | _ => exact ordinary_eq db m s _
      | _ => exact ordinary_eq db m s _
    | _ => exact ordinary_eq db m s _
  | _ => exact ordinary_eq db m s _

def attach (k : ModuleLive.Location) (name : String) (d : Values.Datum) : Code Unit :=
  (ModuleLocals.read locals k).bind fun
    | .value (.callable site _ _) =>
      insist (decide (site = k)) <| .read fun s =>
        insist s.properties.isEmpty <|
          .write {s with properties := [(k,name,d)],events := .write k name d :: s.events}
            (.done ())
    | _ => .blocked "expected function binding"

theorem attach_eq (k : ModuleLive.Location) (name : String) (d : Values.Datum) (s : World) :
    effect (attach k name d) s = (ModuleBindings.attach s k name d).map (Prod.mk ()) := by
  rw [attach,Flow.Linear.sequence,ModuleLocals.read_eq,ModuleBindings.attach]
  change (Option.map _ (ModuleLive.get s.env k) >>= _) = _
  cases ModuleLive.get s.env k with
  | none => rfl
  | some out =>
    cases out with
    | raised => rfl
    | value v =>
      cases v with
      | callable site label kind =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
        cases decide (site = k) with
        | false => rfl
        | true =>
          rw [insist,ite_eq_left rfl,effect]
          cases s.properties.isEmpty <;> rfl
      | _ => rfl

end JsProof.Test262.ModuleBindingsComposition
