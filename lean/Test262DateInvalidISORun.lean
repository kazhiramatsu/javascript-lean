import Test262DateInvalidISORead

/-! Each row is quantified over a fresh clock reading and the old
heap, without an assumption about current time or local timezone. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidISO
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)

def check (p : Program) := p.expectsRange && allowed p.numbers

structure Verified (p : Program) : Prop where
  rangeError : p.expectsRange = true
  distinct : range.typeCtor ≠ realm.typeCtor
  executions : ∀ tick, ∃ u, History tick 0 initial p.numbers u ∧ initial.extendsHeap u

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨ok.1,by decide,fun tick => ?_⟩
  obtain ⟨u,ran⟩ := runs ready ok.2 tick 0
  exact ⟨u,ran,ran.result.1⟩

theorem checked_iff (p : Program) : check p = true ↔ Verified p := by
  constructor
  · exact verified
  · intro proof
    let fixed : Clock := fun _ => ⟨0,by change -limit ≤ 0 ∧ 0 ≤ limit;decide⟩
    obtain ⟨_,done,_⟩ := proof.executions fixed
    exact Bool.and_eq_true_iff.mpr ⟨proof.rangeError,done.result.2⟩

end JsProof.Test262.DateInvalidISO
