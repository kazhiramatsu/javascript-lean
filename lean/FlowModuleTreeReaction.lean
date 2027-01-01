import FlowModuleTreeRun
import Test262ModuleTreeDrive

/-! A queued resume first interprets the continuation's write mode, then
executes precisely its stored suffix. Observer failures reject their
own child promise and the subsequent report job handles that rejection. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleTreeComposition
open ModuleTree (Context Graph World Reaction Job Frame Write Input Instr Source)
open ModuleAsync (V Outcome normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq sequence resume modify_eq)


def react (ctx : Context) : Job → Command
  | (.resume f k,r) => .read fun s => .write (ModuleTree.log s (.resume f.owner.name))
      ((write f.owner k r).bind fun _ => segment ctx f.owner f.capability f.rest)
  | (.fulfilled owner,.fulfilled (.scalar .undef)) => finish ctx owner
  | (.change loc value child,.fulfilled _) =>
    (changeSlot fun s => ModuleTree.assign s loc (.scalar value)).bind fun _ =>
      .read fun t => .write (ModuleTree.log t (.change loc))
        (settle child (.fulfilled (.scalar value)))
  | (.later ref expected child,.fulfilled _) => .read fun s =>
    fetch (ModuleTree.read s ref) fun v =>
      let ok := v.same (.scalar expected)
      .write (ModuleTree.log {s with checks := ok :: s.checks} (.observe ok))
        (settle child (if ok then normal else .rejected (.testError 0)))
  | (.report child,r) => .read fun s => .write (ModuleTree.report s r.isRejection)
      (settle child normal)
  | _ => .blocked "unhandled module job"

theorem react_eq (ctx : Context) (j : Job) (s : World) :
    store (react ctx j) s = ModuleTree.react ctx s j := by
  rcases j with ⟨task,r⟩
  cases task with
  | «resume» f k =>
    rw [react,store_read,store_write,store_then,write_eq,ModuleTree.react]
    cases ModuleTree.write (ModuleTree.log s (.resume f.owner.name)) f.owner k r with
    | none => rfl
    | some => exact segment_eq _ _ _ _ _
  | fulfilled x =>
    rcases r with ⟨v⟩|⟨_⟩
    · cases v with
      | scalar v => cases v <;> first | rfl | exact finish_eq _ _ _
      | _ => rfl
    · rfl
  | change loc v child =>
    cases r with
    | rejected => rfl
    | fulfilled =>
      rw [react,store_then,changeSlot,update_eq,ModuleTree.react]
      cases ModuleTree.assign s loc (.scalar v) with
      | none => rfl
      | some => exact settle_eq _ _ _
  | later ref expected child =>
    cases r with
    | rejected => rfl
    | fulfilled =>
      rw [react,store_read,store_fetch,ModuleTree.react]
      cases ModuleTree.read s ref with
      | none => rfl
      | some => exact settle_eq _ _ _
  | report => exact settle_eq _ _ _

theorem resumed {ctx : Context} {s t : World} {f : Frame} {k : Write} {r : Outcome} :
    Flow.Runs Flow.Linear.machine (react ctx (.resume f k,r)) s () t ↔
      ∃ u, Flow.Runs Flow.Linear.machine (write f.owner k r)
        (ModuleTree.log s (.resume f.owner.name)) () u ∧
        Flow.Runs Flow.Linear.machine (segment ctx f.owner f.capability f.rest) u () t := by
  rw [react,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,h,k⟩; exact ⟨u,h,k⟩
  · rintro ⟨u,h,k⟩; exact ⟨(),u,h,k⟩

end JsProof.Test262.ModuleTreeComposition
