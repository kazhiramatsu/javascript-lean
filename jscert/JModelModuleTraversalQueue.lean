import JModelModuleTraversalVisit
import JModelModuleStep

/-!
Launch in the order assigned by DFS. Pop exactly the front reaction
before invoking it, then poll the resulting queue. The finite observer
is parametrized by an external world which no transition mutates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TraversalQueue
open Test262 Test262.ModuleTraversal
open ModuleStep (changeState)
open ModuleAncestors (Graph Names)

variable {W Q R : Type} {sys : Flow.System (World × W) Q R}
  {db : Code} {g : Graph} {w t : World} {s u : W} {xs : Names}

def beginOne (db : Code) (x : String) : Flow.Plan (World × W) Q R Unit :=
  changeState fun w => ModuleTraversal.start db w x

theorem begin_iff {x} : Flow.Runs sys (beginOne db x) (w,s) () (t,u) ↔
    ModuleTraversal.start db w x = some t ∧ s = u :=
  ModuleStep.step (f:=fun w => ModuleTraversal.start db w x)

theorem already_started {x} (seen : w.started.contains x = true) :
    ¬ Flow.Runs sys (beginOne db x) (w,s) () (t,u) := by
  intro h
  have bad := (begin_iff.mp h).1
  rw [no_restart db seen] at bad
  contradiction

theorem launches_iff :
    Flow.Runs sys (ModuleStep.walk (beginOne db) xs) (w,s) () (t,u) ↔
    Launches db w xs t ∧ s = u := by
  induction xs generalizing w s with
  | nil =>
    rw [ModuleStep.walk,ModuleStep.idle]
    constructor
    · rintro ⟨h,rfl⟩; cases h; exact ⟨.done,rfl⟩
    · rintro ⟨h,rfl⟩; cases h; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [ModuleStep.walked_cons]
    constructor
    · rintro ⟨v,a,h,tail⟩
      obtain ⟨first,rfl⟩ := begin_iff.mp h
      obtain ⟨rest,rfl⟩ := ih.mp tail
      exact ⟨.next first rest,rfl⟩
    · rintro ⟨h,rfl⟩
      cases h with
      | next head rest => exact ⟨_,_,begin_iff.mpr ⟨head,rfl⟩,ih.mpr ⟨rest,rfl⟩⟩

def drainQueue (db : Code) (g : Graph) : Nat → Flow.Plan (World × W) Q R Unit
  | 0 => .blocked "incomplete module reaction queue"
  | n + 1 => .read fun (w,s) =>
    match w.promises.queue with
    | [] => .done ()
    | j :: js =>
      .write (w.pop js,s) ((changeState fun v => react db g v j).bind fun _ => drainQueue db g n)

theorem tick {j js} (head : w.promises.queue = j :: js) {n} :
    Flow.Runs sys (drainQueue db g (n+1)) (w,s) () (t,u) ↔
    ∃ v, react db g (w.pop js) j = some v ∧ Flow.Runs sys (drainQueue db g n) (v,s) () (t,u) := by
  rw [drainQueue,Flow.Runs.read_iff]
  dsimp only
  rw [head,Flow.Runs.write_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨v,a⟩,run,tail⟩
    obtain ⟨r,rfl⟩ := ModuleStep.step.mp run
    exact ⟨v,r,tail⟩
  · rintro ⟨v,r,tail⟩
    exact ⟨(),(v,s),ModuleStep.step.mpr ⟨r,rfl⟩,tail⟩

theorem drained_iff :
    (∃ n, Flow.Runs sys (drainQueue db g n) (w,s) () (t,u)) ↔ Drains db g w t ∧ s = u := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing w with
    | zero => rw [drainQueue] at h; cases h
    | succ n ih =>
      cases head : w.promises.queue with
      | nil =>
        rw [drainQueue,Flow.Runs.read_iff] at h
        dsimp only at h
        rw [head] at h
        cases h
        exact ⟨.done head,rfl⟩
      | cons j js =>
        obtain ⟨v,r,tail⟩ := (tick head).mp h
        have next := ih tail
        exact ⟨.step head r next.1,next.2⟩
  · rintro ⟨h,rfl⟩
    induction h with
    | done empty =>
      refine ⟨1,?_⟩
      rw [drainQueue,Flow.Runs.read_iff]
      dsimp only
      rw [empty]
      exact .done
    | step head action _ ih =>
      obtain ⟨n,tail⟩ := ih
      exact ⟨n+1,(tick head).mpr ⟨_,action,tail⟩⟩

end JsProof.JSCert.Registered.TraversalQueue
