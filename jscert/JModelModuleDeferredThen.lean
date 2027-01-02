import JModelModuleStep
import FlowLinear
import Test262DynamicArgumentLoad
import FlowModuleDeferredExports
import Test262DynamicDeferred

/-!
The promise resolver's then probe is an ordinary read. Even a system
that rejects every request to execute the module body must produce the
same answer without changing the state or cached completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DeferredThen
open Test262 Test262.DynamicDeferred
open ModuleDeferred (Body Cell)
open DynamicActive (Batch Tasks)
open Flow (Runs)
open ModuleStep (changeState step)

variable {S : Type} {sys : ModuleDeferredComposition.System S} {body : Body S}
  {s u : Cell S} {dep : Modules.File} {id : Nat} {b : Batch} {t : Tasks}

theorem ordinary {m : ModuleDeferred.Linked S} {value : ModuleDeferred.Result ModuleLive.V} :
    Runs sys (ModuleDeferredComposition.get m (.name "then")) s value u ↔
      value = .ok ModuleLive.undef ∧ s = u := by
  change Runs sys (.done (.ok ModuleLive.undef)) s value u ↔ _
  rw [Runs.done_iff]
  exact ⟨fun h => ⟨h.1.symm,h.2⟩,fun h => ⟨h.1.symm,h.2⟩⟩

def Delivery (sys : ModuleDeferredComposition.System S) (body : Body S)
    (s : Cell S) (id : Nat) (dep : Modules.File) (b : Batch) (t : Tasks) (u : Cell S) :=
  ∃ req, b.requests = [req] ∧ req.attributes = [] ∧
    Modules.Parse.ascii req.name = some dep.name ∧
    Runs sys (ModuleDeferredComposition.get (namespaceFor body) (.name "then"))
      s (.ok ModuleLive.undef) u ∧
    Runs Flow.Linear.machine
      (changeState (fun q : Tasks => q.settle req.id (.fulfilled (.object id))))
      (b.tasks,()) () (t,())

theorem delivery_iff : Delivery sys body s id dep b t u ↔
    DynamicDeferred.deliver body s id dep b = some (t,u) := by
  constructor
  · rintro ⟨req,requests,attrs,name,read,ran⟩
    obtain ⟨_,rfl⟩ := ordinary.mp read
    rw [DynamicDeferred.deliver,requests]
    refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
    · rw [attrs,decide_eq_true name]
      rfl
    · exact Objects.Assign.bind_some_iff.mpr ⟨t,(step.mp ran).1,rfl⟩
  · intro h
    rw [DynamicDeferred.deliver] at h
    rcases requests : b.requests with _ | ⟨req,tail⟩ <;> rw [requests] at h
    · contradiction
    cases tail with
    | cons => contradiction
    | nil =>
      obtain ⟨_,valid,h⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨attrs,name⟩ := Bool.and_eq_true_iff.mp (DynamicArgument.guard_ok valid)
      change (do let next ← b.tasks.settle req.id (.fulfilled (.object id)); pure (next,s)) =
        some (t,u) at h
      obtain ⟨next,settled,done⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj done)
      subst u
      subst t
      exact ⟨req,requests,List.isEmpty_iff.mp attrs,of_decide_eq_true name,
        ordinary.mpr ⟨rfl,rfl⟩,step.mpr ⟨settled,rfl⟩⟩

theorem unchanged (h : Delivery sys body s id dep b t u) :
    s = u ∧ ∀ other : Body S, ∀ machine, Delivery machine other s id dep b t s := by
  obtain ⟨req,requests,attrs,name,read,ran⟩ := h
  exact ⟨(ordinary.mp read).2,fun _ _ =>
    ⟨req,requests,attrs,name,ordinary.mpr ⟨rfl,rfl⟩,ran⟩⟩

end JsProof.JSCert.Registered.DeferredThen
