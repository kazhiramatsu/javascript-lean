import JModelModuleLogic
import FlowModuleEffects
import FlowModuleLiveFile

/-!
Some dynamic clients require the link and order computations themselves
to finish within the source budgets. Keep both checks, use the VM for
environment creation and every body action, and recover the relational
evaluation without assuming those budgets for arbitrary derivations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModulePlanned

attribute [local congr] ModuleLogic.witness
open Test262
open ModuleLive (database)
open ModuleEffects (Model projected)
open ModuleEffectsComposition (Trace)
variable {P A W : Type} {m : Model P A W} {us : List P} {root : String} {t : W}

def Executed (m : Model P A W) (us : List P) (root : String) (t : W) :=
  let g := projected m us
  let db := database g
  Modules.link db root = some .ready ∧
    ∃ s sorted, ModuleLiveComposition.Created db [] g s ∧ ModuleLive.plan g root = some sorted ∧
      Trace m us db (m.start s) sorted t

theorem executed_iff : Executed m us root t ↔ ModuleEffects.complete m us root = some t := by
  simp only [Executed,ModuleLiveComposition.instantiate_iff,ModuleEffectsComposition.trace_iff]
  unfold ModuleEffects.complete
  dsimp only
  constructor
  · rintro ⟨linked,s,sorted,created,order,ran⟩
    rw [linked]
    change (ModuleLive.instantiate _ _ >>= _) = _
    exact Objects.Assign.bind_some_iff.mpr ⟨_,created,Objects.Assign.bind_some_iff.mpr
      ⟨_,order,ModuleEffects.Runs.result m ran⟩⟩
  · intro done
    cases linked : Modules.link (database (projected m us)) root with
    | none => rw [linked] at done; cases done
    | some status =>
      rw [linked] at done
      cases status with
      | missing | invalid | ambiguous => cases done
      | ready =>
        change (ModuleLive.instantiate _ _ >>= _) = _ at done
        obtain ⟨s,created,rest⟩ := Objects.Assign.bind_some_iff.mp done
        obtain ⟨sorted,order,ran⟩ := Objects.Assign.bind_some_iff.mp rest
        exact ⟨rfl,s,sorted,created,order,ModuleEffects.runs m ran⟩

theorem evaluated (h : Executed m us root t) :
    ModuleEffectsComposition.Evaluated m us root t :=
  ModuleEffectsComposition.sound m (executed_iff.mp h)

theorem unique {u} (h : Executed m us root t)
    (other : ModuleEffectsComposition.Evaluated m us root u) : t = u :=
  ModuleEffectsComposition.unique m (evaluated h) other

end JsProof.JSCert.Registered.ModulePlanned
