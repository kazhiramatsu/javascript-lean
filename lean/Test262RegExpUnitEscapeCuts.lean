import Test262RegExpUnitEscape

/-! Compose checked row groups and prove the intrinsic frame at the
end. Every ticket transition is the same full-heap equation used by
the raw-unit replay. The syntax failures have a separate premise. -/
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

def join (xs ys : List Row) := xs ++ ys

def passed (x : Ticket) (ys : List Row) := success x.restore ys

theorem merge (a b : List Row) (x y : Ticket)
    (first : RegExpRawUnits.part x a = y.result) (rest : passed y b = true) :
    passed x (a ++ b) = true := by
  unfold passed success
  rw [RegExpRawUnits.append_walk a b (t := y.restore) first]
  exact rest

theorem retained (xs ys : List Objects.Object) : kept xs (xs ++ ys) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ih⟩

theorem end_ok (x : Ticket) : passed x [] = true :=
  retained initial.heap.nodes x.nodes

def badRows (p : Program) := p.errors.all (checks rejects)

theorem begin_ok (p : Program) (ok : passed RegExpRawUnits.root p.valid = true)
    (faults : badRows p = true) : check p = true :=
  Bool.and_eq_true_iff.mpr ⟨ok,faults⟩

end JsProof.Test262.RegExpUnitEscape
