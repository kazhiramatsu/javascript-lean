import JModelModuleLogic
import JModelModuleFrontier
import JModelModuleComponentTurns

/-!
Relate the exact frontier budget to the cycle owner. On successful
delivery, readiness must hold even for a missing export. Its first read
runs the leaf and caches success. Later reads do not append another event.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ComponentResult

attribute [local congr] ModuleLogic.witness
open Test262 Test262.ModuleComponent
open Flow.Linear (machine)
open Flow (Runs)

variable {p : ModuleComponent.Program}

def Owner (p : ModuleComponent.Program) :=
  ∃ xs, Runs machine (Frontier.scan (Modules.loadBudget (p.inputs false).db) [] [p.middle.code.dep])
    (p.inputs false) xs (p.inputs false) ∧ p.cycle.waitFor xs = [p.starter.name]

theorem owner_iff : Owner p ↔ p.dependencies = some [p.starter.name] := by
  simp only [Owner,Flow.Linear.runs_iff,Frontier.effect_eq,Program.dependencies,ModuleFrontier.gather]
  cases ModuleFrontier.walk _ _ _ _ with
  | none => exact ⟨fun ⟨_,h,_⟩ => (nomatch h),fun h => nomatch h⟩
  | some xs =>
    constructor
    · rintro ⟨_,h,found⟩
      cases h
      exact congrArg some found
    · intro h
      exact ⟨xs,rfl,Option.some.inj h⟩

def Ready (p : ModuleComponent.Program) :=
  SyncCheck.Available (p.inputs true) p.middle.code.dep true

theorem required (owner : Owner p) {a b log}
    (ran : ModuleComponent.run p a b = some (.done log)) : Ready p := by
  rw [Ready,SyncCheck.budget_iff]
  unfold ModuleComponent.run at ran
  rw [Queue.sameTurns] at ran
  change List.foldlM (advance p)
    (.suspended [p.member.code.event,p.starter.code.before])
    [.release,.resumed,.ancestors,.inspected] = _ at ran
  rw [List.foldlM_cons,waiting (owner_iff.mp owner)] at ran
  change List.foldlM (advance p)
    (.resumed p.starter.name [p.member.code.event,p.starter.code.before,
      p.release.code.event,p.starter.code.after]) [.ancestors,.inspected] = _ at ran
  rw [List.foldlM_cons,advance,ite_eq_left rfl,activate,ModuleSync.demand] at ran
  cases ready : ModuleSync.ready _ _ with
  | none => rw [ready] at ran; cases ran
  | some b =>
    cases b with
    | false => rw [ready] at ran; cases ran
    | true => rfl

theorem once (ready : Ready p) (key : p.middle.code.key ≠ "then") (xs : Log) :
    Runs machine
      (SyncCheck.demand (p.inputs true) p.middle.code.dep
        (operation p.middle.code.key p.leaf.code.event))
      ⟨xs,none⟩ (.ok ModuleLive.undef) ⟨xs ++ [p.leaf.code.event],some (.ok ())⟩ ∧
    Runs machine
      (SyncCheck.demand (p.inputs true) p.middle.code.dep
        (operation p.middle.code.key p.leaf.code.event))
      ⟨xs,some (.ok ())⟩ (.ok ModuleLive.undef) ⟨xs,some (.ok ())⟩ := by
  have h := SyncCheck.budget_iff.mp ready
  refine ⟨SyncCheck.demand_iff.mpr (read_once h key _ _),SyncCheck.demand_iff.mpr ?_⟩
  rw [ModuleSync.demand,h]
  exact congrArg some (read_again key xs _)

def AllOrders (p : ModuleComponent.Program) :=
  ∀ a b, ComponentTurns.Reactions a b ∧
    ComponentTurns.Visit p ComponentTurns.turns .linked (.done p.root.code.expected)

theorem orders_iff : AllOrders p ↔
    ∀ a b, ModuleComponent.run p a b = some (.done p.root.code.expected) := by
  exact forall_congr' fun _ => forall_congr' fun _ => ComponentTurns.completed_iff

theorem expected_iff (owner : Owner p) (key : p.middle.code.key ≠ "then") :
    AllOrders p ↔ Ready p ∧ output p = p.root.code.expected := by
  rw [orders_iff]
  constructor
  · intro all
    have ran := all false false
    have ready := required owner ran
    rw [executed (owner_iff.mp owner) (SyncCheck.budget_iff.mp ready) key] at ran
    exact ⟨ready,Stage.done.inj (Option.some.inj ran)⟩
  · rintro ⟨ready,eq⟩ a b
    rw [← eq]; exact executed (owner_iff.mp owner) (SyncCheck.budget_iff.mp ready) key a b

end JsProof.JSCert.Registered.ComponentResult
