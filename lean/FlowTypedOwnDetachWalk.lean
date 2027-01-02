import FlowForInWalk
import FlowTypedOwnEnumerate
import FlowTypedIndexQuery
import FlowTypedOwnDirect
import Test262TypedOwnDetach

/-! Detachment removes the indexed prefix, but ordinary fields would
still be visible. Expose the empty own list, absent descriptors and
silent for-in visits under the original prototype assumptions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnDetachComposition
open TypedOwnDetach
open Objects (Heap ObjectId)
open Objects.TypedArrays (Element)
open TypedArrayStates (Layout bufferId)
open Flow.Linear (Code)
open DataViewFlow (Trace)
open Flow.ForInLoop (Completed walk completed_iff)
variable {p : TypedOwnDetach.Program} {e : Element} {l : Layout} {n : Nat}
open Objects.ForIn (start Silent)
open Flow.ForInLoop (compile models)
open TypedArrayIndexComposition (own own_eq)

def EmptyView (l : Layout) (n : Nat) :=
  ∀ (S : Type) (h : Heap S) (proto : Option ObjectId),
    let w := l.record (.live n)
    h.node w.id = some {prototype:=proto} → Silent h proto →
      Flow.TypedOwn.Listed (l.record .detached) {prototype:=proto} [] ∧
      (∀ le bytes k route, TypedArrayIndex.Classified k route →
        Trace (own ⟨l.record .detached,le,bytes⟩ h k) () none ()) ∧
      (∀ body, Completed (compile body) h (start w.id) [] h)

theorem empty_iff : EmptyView l n ↔ Bare l n := by
  refine forall_congr' fun S => forall_congr' fun h => forall_congr' fun proto =>
    forall_congr' fun _ => forall_congr' fun _ => and_congr Flow.TypedOwn.listed_iff
      (and_congr ?_ (forall_congr' fun body => completed_iff (models body)))
  refine forall_congr' fun le => forall_congr' fun data => forall_congr' fun k =>
    forall_congr' fun route => forall_congr' fun _ => ?_
  rw [Trace,Flow.Linear.Query.trace,own_eq]

def add : Flow.ForInLoop.Actions Nat :=
  fun _ => .read fun h => .write {h with extra := h.extra + 1} (.done ())

theorem add_models : Flow.ForInLoop.Models add count := fun _ _ => rfl

theorem counted_iff :
    Trace (walk add 12 (start 0)) projection [] projection ↔
      Objects.ForIn.Walk count projection (start 0) [] projection := by
  constructor
  · exact fun tr => (completed_iff add_models).mp ⟨12,tr⟩
  · intro _
    rw [Trace,Flow.Linear.trace_iff,Flow.ForInLoop.walk_effect add_models]
    rfl

end JsProof.Test262.TypedOwnDetachComposition
