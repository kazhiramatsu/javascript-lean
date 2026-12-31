import Test262FunctionQueuedSearchTransfer

/-! Iteration resumes in the updated heap after the sole emitted key. Its enumerable array index is followed by non-enumerable length and push, so the notification is not repeated. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionQueuedSearch
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open FunctionHeritage (take tight startOf assertion Picked Written project put)

def Walked (strict expose : Bool) (q : Text) (pos : Nat) :=
  let h := waiting expose q
  let t := finalState expose q pos
  let body := fire strict expose q pos
  Objects.ForIn.Walk body h (Objects.ForIn.start queue) [ascii "0"] t ∧
    t.node queue = h.node queue ∧ t.node 1 = h.node 1 ∧ t.node 0 = h.node 0 ∧
    Get FunctionSurface.call t queue Assign.lengthKey (.object queue) 4 (.normal (num 1),t)

theorem one_key {body : Objects.ForIn.Body Unit} {h t : Store}
    (head : h.node queue = some singletonQueue)
    (work : body (ascii "0") h = some t)
    (same : t.node queue = some singletonQueue)
    (proto : t.node 1 = some (plain [(key "push",FunctionSurface.intrinsic 3)]))
    (root : t.node 0 = some {}) :
    Objects.ForIn.Walk body h (Objects.ForIn.start queue) [ascii "0"] t := by
  let c := Objects.ForIn.start queue
  let after := c.mark (ascii "0") [ascii "length"]
  let rest := after.mark (ascii "length") []
  let up := rest.up singletonQueue
  let done_ := up.mark (ascii "push") []
  let last := done_.up (plain [(key "push",FunctionSurface.intrinsic 3)])
  refine .emit (next:=after) ?_ work (.skip (next:=rest) ?_ (.skip (next:=up) ?_
    (.skip (next:=done_) ?_ (.skip (next:=last) ?_ (.skip (next:=last.up {}) ?_ (.done ?_))))))
  · exact Objects.ForIn.step_iff.mp ((Objects.ForIn.step_ready rfl head).trans (by rfl'))
  · exact Objects.ForIn.step_iff.mp ((Objects.ForIn.step_ready rfl same).trans rfl)
  · exact Objects.ForIn.step_iff.mp ((Objects.ForIn.step_ready rfl same).trans rfl)
  · exact Objects.ForIn.step_iff.mp ((Objects.ForIn.step_ready rfl proto).trans rfl)
  · exact Objects.ForIn.step_iff.mp ((Objects.ForIn.step_ready rfl proto).trans rfl)
  · exact Objects.ForIn.step_iff.mp ((Objects.ForIn.step_ready rfl root).trans rfl)
  · exact Objects.ForIn.step_iff.mp rfl

theorem walked (strict expose q pos) : Walked strict expose q pos :=
  ⟨one_key rfl (moved strict expose q pos) rfl rfl rfl,rfl,rfl,rfl,get_iff.mpr rfl⟩

theorem no_more {strict expose q pos keys heap} (other :
    Objects.ForIn.Walk (fire strict expose q pos) (waiting expose q) (Objects.ForIn.start queue)
      keys heap) :
    keys = [ascii "0"] ∧ heap = finalState expose q pos :=
  other.deterministic (walked strict expose q pos).1

end JsProof.Test262.FunctionQueuedSearch
