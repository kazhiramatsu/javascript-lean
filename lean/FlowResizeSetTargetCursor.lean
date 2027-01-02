import FlowResizeTypedNextRead
import FlowTypedArrayMember
import FlowTypedRABGate
import Test262TypedRABSetTargetIterate

/-! The source here is an ordinary dense array. A successful iterator
step and each own-property lookup must agree on the same element.
The cached input column supplies a constant length, even at the last
call. The result publication uses no extra allocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABSetTarget.Input (layout Level calls ops)
open ByteConversions (Column atIndex)
open Objects.Iteration
open Flow.Linear (effect sequence)
open Flow.TypedIteration (pick publish progress)
variable {ys : Column} {c : Level} {out : Indexed.Answer Unit}

def data (ys : Column) : Indexed.Cells := fun i => (atIndex ys i).map Objects.Value.primitive

theorem picked (ys : Column) (a n : Nat) (k : Indexed.Kind) (c : Level) :
    effect (pick layout (data ys) n k) c = Indexed.select (ops ys) a n c k := by
  cases k with
  | key => rfl
  | value | entry =>
    rw [pick,Flow.Linear.lookup,Indexed.select]
    dsimp only [data,ops]
    cases atIndex ys n <;> rfl

theorem progressed (ys : Column) (a n : Nat) (k : Indexed.Kind) (c : Level) :
    effect (progress layout (data ys) n k ys.length) c =
      Indexed.perform (ops ys) a n k ys.length c := by
  rw [progress,Indexed.perform]
  by_cases small : ys.length ≤ Objects.ArraySearch.limit
  · rw [ite_eq_left small,ite_eq_left small]
    by_cases live : n < ys.length
    · rw [ite_eq_left live,ite_eq_left live,effect,effect,sequence,picked ys a]
      cases Indexed.select (ops ys) a n (Indexed.advance c n) k with
      | none => rfl
      | some pair =>
        obtain ⟨v,t⟩ := pair
        exact Flow.TypedIteration.publish_eq layout v false t
    · rw [ite_eq_right live,ite_eq_right live,effect,effect]
      exact Flow.TypedIteration.publish_eq layout .undef true (Indexed.stopped c)
  · rw [ite_eq_right small,ite_eq_right small];rfl

def pull (ys : Column) : Code Level Nat :=
  .read fun c =>
    match c.cursor.source with
    | none => publish layout .undef true
    | some _ => progress layout (data ys) c.cursor.index c.cursor.kind ys.length

theorem pull_eq (ys : Column) (c : Level) :
    effect (pull ys) c = Indexed.next (ops ys) c := by
  rw [pull,effect,Indexed.next]
  cases c.cursor.source with
  | none => exact Flow.TypedIteration.publish_eq layout .undef true c
  | some id => exact progressed ys id c.cursor.index c.cursor.kind c

theorem pull_iff :
    Trace (pull ys) c out.1 out.2 ↔ Indexed.Step (ops ys) c out := by
  rw [Trace,Flow.Linear.trace_iff,pull_eq,Indexed.step_iff]

end JsProof.Test262.ResizeSetTarget
