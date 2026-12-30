import ObjectRegExpBadFixedScript
import Test262RegExpRawUnitsCuts

/-! Test a frame over the projected ordinary initial realm. Reading
any node of its immutable prefix gives exactly its earlier value.
This permits later error checks to use the same heap as the matches. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 4800000
namespace JsProof.Test262.RegExpUnitEscape
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open StringFlags (Realm)
open RegExpRawUnits (walk Ticket initial Row)
open RegExpBadFixed (rejected Rejected rejects)
open RegExpDynamicChecks (Extends checks Expected)

def kept : List Objects.Object → List Objects.Object → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => decide (x = y) && kept xs ys

theorem framed {xs ys : List Objects.Object} {a b : StringScripts.State}
    (ok : kept xs ys = true) (old : (Heap.mk xs a).node i = some o) :
    (Heap.mk ys b).node i = some o := by
  induction xs generalizing ys i with
  | nil => cases i <;> cases old
  | cons x xs ih =>
    cases ys with
    | nil => cases ok
    | cons y ys =>
      obtain ⟨same,next⟩ := Bool.and_eq_true_iff.mp ok
      have eq := of_decide_eq_true same
      subst y
      cases i with
      | zero => exact old
      | succ i => exact ih (i := i) next old

def frame (r : Realm) := kept initial.heap.nodes r.heap.nodes

theorem extends_initial (ok : frame r = true) : Extends r.heap :=
  fun _ _ old => framed ok old

structure Program where
  valid : List Row
  errors : List Text
  deriving Lean.ToExpr

def success (r : Realm) (qs : List Row) := (walk r qs).any frame

theorem completed (ok : success r qs = true) :
    ∃ u, walk r qs = some u ∧ Extends u.heap := by
  unfold success at ok
  cases hit : walk r qs with
  | none => rw [hit] at ok;cases ok
  | some u => rw [hit] at ok;exact ⟨u,rfl,extends_initial ok⟩

end JsProof.Test262.RegExpUnitEscape
