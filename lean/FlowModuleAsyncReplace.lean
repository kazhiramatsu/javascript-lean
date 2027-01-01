import FlowModuleAsyncReaction

/-! Replace a promise in a captured binding between iterations. The
binding receives the fresh child. Its parent has already settled. The
observer of the previous child stays attached to that earlier slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

open ModuleAsync (Update)

def replace (x : String) (steps : List Update) : Command :=
  insist (!steps.isEmpty) ((started normal).bind fun parent =>
    (attach parent (fun id => .replace id x steps)).bind fun child =>
      changeSlot fun s => ModuleAsync.bind s x (.promise child))

theorem replace_eq (x : String) (steps : List Update) (s : World) :
    store (replace x steps) s = ModuleAsync.replacePromise s x steps := by
  rw [replace,store_test,store_bind,started_eq,ModuleAsync.replacePromise]
  cases !steps.isEmpty
  · rfl
  · cases ModuleAsync.started s normal with
    | none => rfl
    | some p =>
      rcases p with ⟨parent,t⟩
      dsimp only [guard,Option.bind_eq_bind,Option.bind]
      rw [store_bind,attach_eq]
      rcases ModuleAsync.attach t parent (fun id => .replace id x steps) with _|⟨child,u⟩
      · rfl
      · exact update_eq (fun w => ModuleAsync.bind w x (.promise child)) u

def job (id : Nat) (x : String) (steps : List Update) : Outcome → Command
  | .rejected r => settle id (.rejected r)
  | .fulfilled _ =>
    match steps with
    | [] => .blocked "missing update"
    | action :: tail =>
      (if tail.isEmpty then (.done () : Command) else replace x tail).bind fun _ =>
        .read fun s => .write (ModuleAsync.push s (.number (.ofNat action.value)))
          (settle id (.fulfilled (.scalar (.flag action.result))))

theorem job_eq (id : Nat) (x : String) (steps : List Update) (r : Outcome) (s : World) :
    store (job id x steps r) s = ModuleAsync.replaceJob s id x steps r := by
  cases r with
  | rejected => exact settle_eq ..
  | fulfilled =>
    cases steps with
    | nil => rfl
    | cons head tail =>
      rw [job,ModuleAsync.replaceJob]
      dsimp only
      rw [store_then]
      cases tail.isEmpty with
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl,show store (.done () : Command) s = some s from rfl]
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [store_read,store_write,settle_eq]
      | false =>
        rw [ite_eq_right (by decide : ¬false = true),ite_eq_right (by decide : ¬false = true),replace_eq]
        cases ModuleAsync.replacePromise s x tail with
        | none => rfl
        | some t =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [store_read,store_write,settle_eq]

theorem attached {s : World} {id : Nat} {r : Outcome}
    (present : s.engine.lookup id = some (.settled r)) (old : id < s.engine.fresh)
    (make : Nat → Reaction) :
    ∃ t, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (attach id make) s)
      (Flow.VM.start (.done s.engine.fresh) t) ∧
      t.engine.queue = s.engine.queue ++ [(make s.engine.fresh,r)] ∧
      t.engine.lookup s.engine.fresh = some (.pending []) := by
  obtain ⟨t,hit,queue,pending⟩ := ModuleAsync.install_behind present old make
  exact ⟨t,Flow.Linear.trace_iff.mpr ((attach_eq ..).trans hit),queue,pending⟩

end JsProof.Test262.ModuleAsyncComposition
