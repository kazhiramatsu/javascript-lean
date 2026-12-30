import Test262DateCarryOverflowRead

/-! The first Date is preserved, including its invalid internal slot,
when the second fresh Date receives the setter call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateCarryOverflow
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateStatic.Example (table)
set_option exponentiation.threshold 4096

def check (p : Program) :=
  valid p.staticUTC && valid p.construct && valid p.setter

def Verified (p : Program) : Prop :=
  Static p.staticUTC initial ∧
  ∃ i t j mid u, Direct p.construct initial i t ∧ Setter p.setter t j mid u ∧
    i ≠ j ∧ DateRealm.Holds table.realm u i .invalid ∧
    DateRealm.Holds table.realm u j .invalid ∧ Ready u

theorem verified {p : Program} (h : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨i,t,first,active⟩ := direct ready h.1.2
  obtain ⟨j,mid,u,last⟩ := update active h.2
  obtain ⟨node,slot⟩ := last.prior.2 _ _ first.alloc.holds.node
  refine ⟨statics ready h.1.1,i,t,j,mid,u,first,last,?_,
    ⟨node,slot.trans first.alloc.holds.slot,trivial⟩,last.writes.value,active.keep last.prior⟩
  intro eq
  have earlier := first.alloc.holds.node
  rw [eq,last.alloc.fresh] at earlier
  cases earlier

end JsProof.Test262.DateCarryOverflow
