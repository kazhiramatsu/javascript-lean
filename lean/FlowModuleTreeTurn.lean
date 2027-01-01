import FlowModuleTreeReaction
import FlowLinearUntilCut

/-! Root work takes priority over queued jobs as soon as all direct
children are finished. Each remaining turn dequeues exactly the head. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleTreeComposition
open ModuleTree (Context Graph World Reaction Job Frame Write Input Instr Source)
open ModuleAsync (V Outcome normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq sequence resume modify_eq)


def progress (ctx : Context) : ModuleTree.Turn → Command
  | .stop => .blocked "no work"
  | .root => start ctx ctx.root
  | .job j tail => .read fun s => .write (ModuleTree.pop s tail) (react ctx j)

def turn (ctx : Context) : Task (Option Unit) :=
  .read fun s => match ModuleTree.pick ctx s with
  | .stop => .done (some ())
  | work => (progress ctx work).bind fun _ => .done none

theorem progress_eq (ctx : Context) (work : ModuleTree.Turn) (s : World) :
    store (progress ctx work) s = ModuleTree.progress ctx s work := by
  cases work with
  | stop => rfl
  | root => exact start_eq _ _ _
  | job => exact react_eq _ _ _

variable {ctx : Context} {s t : World}

theorem terminal :
    effect (turn ctx) s = some (some (),t) ↔ ModuleTree.pick ctx s = .stop ∧ s = t := by
  rw [turn,effect]
  cases ModuleTree.pick ctx s with
  | stop =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  | root | job =>
    dsimp only
    rw [resume]
    refine ⟨?_, fun ⟨h,_⟩ => nomatch h⟩
    generalize store _ s = opt
    cases opt <;> intro h <;> cases h

theorem moved :
    effect (turn ctx) s = some (none,t) ↔
      ModuleTree.progress ctx s (ModuleTree.pick ctx s) = some t := by
  rw [turn,effect]
  cases ModuleTree.pick ctx s with
  | stop => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | root | job =>
    dsimp only
    rw [resume,progress_eq]
    generalize ModuleTree.progress ctx s _ = opt
    cases opt <;> constructor <;> intro h <;> cases h <;> rfl

theorem next (h : effect (turn ctx) s = some (none,t)) :
    (s.failed = false ∧ s.pending = [] ∧ ctx.root.name ∉ s.started ∧
      Flow.Runs Flow.Linear.machine (start ctx ctx.root) s () t) ∨
    (∃ j tail, s.engine.queue = j :: tail ∧ ModuleTree.unblock ctx s = false ∧
      Flow.Runs Flow.Linear.machine (react ctx j) (ModuleTree.pop s tail) () t) := by
  rw [moved] at h
  cases hit : ModuleTree.pick ctx s with
  | stop => rw [hit] at h; cases h
  | root =>
    obtain ⟨ok,all,fresh⟩ := ModuleTree.pick_root hit
    rw [hit] at h
    exact .inl ⟨ok,all,fresh,Flow.Linear.store_iff.mpr ((start_eq _ _ _).trans h)⟩
  | job j tail =>
    obtain ⟨head,waiting⟩ := ModuleTree.next_job hit
    rw [hit] at h
    exact .inr ⟨j,tail,head,waiting,Flow.Linear.store_iff.mpr ((react_eq _ _ _).trans h)⟩

abbrev Drive (ctx : Context) (s t : World) := Flow.Linear.Until.Trace (turn ctx) s () t

theorem drive_iff :
    Drive ctx s t ↔ ModuleTree.Drives ctx s t := by
  rw [Drive,Flow.Linear.Until.trace_iff]
  constructor
  · rintro ⟨_,path⟩
    generalize () = a at path
    induction path with
    | @stop _ a _ h => cases a; obtain ⟨ok,rfl⟩ := terminal.mp h; exact .stop ok
    | next h _ ih => exact .step rfl (moved.mp h) ih
  · intro d
    induction d with
    | stop hit => exact ⟨1,.stop (terminal.mpr ⟨hit,rfl⟩)⟩
    | step hit old _ ih =>
      obtain ⟨n,tail⟩ := ih
      exact ⟨n+1,.next (moved.mpr (by rw [hit]; exact old)) tail⟩

end JsProof.Test262.ModuleTreeComposition
