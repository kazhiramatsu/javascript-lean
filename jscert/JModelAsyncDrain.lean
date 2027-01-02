import JModelAsyncDriver

/-!
Expose a handled drain even when the assertion observer rejects the data.
Changing that last check leaves the launch, each handler and the budget
unchanged. The actual client can then be recovered over the same history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncDriver
open Test262
open AsyncEdge (Driver World)

variable {W K D : Type} {w : W} {d : Driver K D} {s t : World K D} {js : List (Async.Job K)}

def observeAll (d : Driver K D) : Driver K D := {d with accept := fun _ => true}

def Drains (w : W) (d : Driver K D) (s : World K D) (js : List (Async.Job K)) (t : World K D) :=
  Path w (observeAll d) s js t

theorem drains_iff : Drains w d s js t ↔ d.launch = some s ∧
    Reactions.Runs d.engine s js t ∧ t.tasks.unhandled = [] := by
  rw [Drains,path_iff]
  exact ⟨fun h => ⟨h.start,h.steps,h.accepted.2⟩,fun h => ⟨h.1,h.2.1,rfl,h.2.2⟩⟩

theorem path_checked : Path w d s js t ↔ Drains w d s js t ∧ d.accept t.data = true := by
  rw [path_iff,drains_iff]
  exact ⟨fun h => ⟨⟨h.start,h.steps,h.accepted.2⟩,h.accepted.1⟩,
    fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2⟩⟩

theorem Drains.answer (h : Drains w d s js t) :
    Executes w d ↔ d.accept t.data = true := by
  constructor
  · rintro ⟨first,history,last,run⟩
    obtain ⟨checked,yes⟩ := path_checked.mp run
    obtain ⟨_,_,rfl⟩ := (path_iff.mp h).deterministic (path_iff.mp checked)
    exact yes
  · exact fun yes => ⟨s,js,t,path_checked.mpr ⟨h,yes⟩⟩

theorem Drains.budget (h : Drains w d s js t) (fuel : Nat) :
    d.run fuel = some t ↔ js.length ≤ fuel :=
  (path_iff.mp h).replay fuel

end JsProof.JSCert.Registered.AsyncDriver
