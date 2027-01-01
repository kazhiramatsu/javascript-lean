import FlowModuleGlobalAccess
import FlowModulePrograms

/-!
Acquire the receiver before looking up an action's operands. A property
assertion reads without changing either store. A callback can update
the captured owner's binding but leaves the helper counter intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleGlobalComposition
open ModuleGlobal (World Host Action Receiver Source)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

def command (h : Host) (db : Modules.Table) (owner : String) : Action → Code Unit
  | .core c => ModuleLocals.core locals db owner c
  | .capture x via =>
    (acquire h via).bind fun _ => bindValue ⟨owner,x⟩ .globalObject
  | .write base key payload =>
    (access h owner base).bind fun _ =>
      insist (ModuleGlobal.fresh key) <|
        (query fun s => ModuleGlobal.assign s.props owner key payload).bind fun props =>
          record fun s => {s with props}
  | .test base key how =>
    (access h owner base).bind fun _ =>
      insist (ModuleGlobal.allowedCheck key how) <|
        (query fun s => ModuleGlobal.observe s.props key how).bind fun ok =>
          insist ok (.done ())
  | .call base key =>
    (access h owner base).bind fun _ => insist (ModuleGlobal.fresh key) (invoke key)

theorem command_eq (h : Host) (db : Modules.Table) (owner : String) (a : Action) (s : World) :
    effect (command h db owner a) s =
      (ModuleGlobal.step h db owner s a).map (Prod.mk ()) := by
  cases a with
  | core c =>
    rw [command,ModuleLocals.core_eq,ModuleGlobal.step]
    change Option.map _ (ModuleLive.step db owner s.locals c) = _
    cases ModuleLive.step db owner s.locals c <;> rfl
  | capture x via =>
    rw [command,Flow.Linear.sequence,acquire,effect,ModuleGlobal.step]
    cases ModuleGlobal.acquire h via with
    | none => rfl
    | some v =>
      cases v with
      | globalObject =>
        change effect (bindValue ⟨owner,x⟩ .globalObject)
          {s with helpers := s.helpers + ModuleGlobal.count via} = _
        rw [bindValue_eq]
        dsimp only [Option.bind_eq_bind,Option.bind]
        cases ModuleLive.normal (ModuleLive.setValue s.locals ⟨owner,x⟩ .globalObject) <;> rfl
      | _ => rfl
  | write base key payload =>
    rw [command,Flow.Linear.sequence,access_eq,ModuleGlobal.step]
    cases ModuleGlobal.access h owner s base with
    | none => rfl
    | some u =>
      dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
      cases ModuleGlobal.fresh key with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,after_query]
        dsimp only [guard]
        cases ModuleGlobal.assign u.props owner key payload <;> rfl
  | test base key how =>
    rw [command,Flow.Linear.sequence,access_eq,ModuleGlobal.step]
    cases ModuleGlobal.access h owner s base with
    | none => rfl
    | some u =>
      dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
      cases ModuleGlobal.allowedCheck key how with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,after_query]
        dsimp only [guard]
        rcases ModuleGlobal.observe u.props key how with _|(_|_) <;> rfl
  | call base key =>
    rw [command,Flow.Linear.sequence,access_eq,ModuleGlobal.step]
    cases ModuleGlobal.access h owner s base with
    | none => rfl
    | some u =>
      dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
      cases ModuleGlobal.fresh key with
      | false => rfl
      | true => exact invoke_eq key u

variable {h : Host} {db : Modules.Table} {owner key : String} {base : Receiver} {s t : World}

theorem command_iff {a : Action} : Runs machine (command h db owner a) s () t ↔
    ModuleGlobal.step h db owner s a = some t := ModuleLocals.exact_step (command_eq h db owner a s)

def actions (h : Host) : ModulePrograms.Actions (ModuleGlobal.model h) :=
  ⟨command h,command_iff⟩

theorem callback (ran : Runs machine (command h db owner (.call base key)) s () t) :
    ∃ mid address d, Runs machine (access h owner base) s () mid ∧
      ModuleGlobal.find key s.props = some (.update address d) ∧
      Runs machine (ModuleLiveComposition.assign address (.scalar d)) s.locals
        (.value (.scalar d)) t.locals ∧ t.props = s.props ∧ t.helpers = mid.helpers := by
  rw [command,Flow.Runs.bind_iff] at ran
  obtain ⟨⟨⟩,mid,receiver,rest⟩ := ran
  obtain ⟨localsEq,propsEq,_⟩ := access_frame receiver
  cases valid : ModuleGlobal.fresh key with
  | false => rw [valid] at rest; cases rest
  | true =>
    rw [valid,insist,ite_eq_left rfl] at rest
    rw [ModuleLocals.exact_step (invoke_eq key mid),ModuleGlobal.invoke,propsEq] at rest
    cases found : ModuleGlobal.find key s.props with
    | none => rw [found] at rest; cases rest
    | some prop =>
      rw [found] at rest
      cases prop with
      | data => cases rest
      | update address d =>
        dsimp only at rest
        rw [localsEq] at rest
        obtain ⟨env,written,eq⟩ := Objects.Assign.bind_some_iff.mp rest
        cases eq
        refine ⟨mid,address,d,receiver,rfl,?_,rfl,rfl⟩
        rw [ModuleLiveComposition.assign_iff]
        unfold ModuleLive.normal ModuleLive.setValue at written
        rw [ModuleLive.setValue]
        cases old : ModuleLive.slot address s.locals with
        | none => rw [old] at written; cases written
        | some cell =>
          rw [old] at written
          rcases cell with ⟨_|_,_|_⟩|⟨_⟩ <;> cases written <;> rfl

end JsProof.Test262.ModuleGlobalComposition
