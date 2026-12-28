import Test262JumpCatchTrace

/-!
For every safe limit at least two the guard is reached exactly at the limit for continue. Break has one throw and one iteration. Both variants preserve y and record every caught payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpCatch
open GeneratorMeta (num V)

def ticks (p : Program) : Nat := if p.continuing then p.limit else 1
def faults (p : Program) : Nat := if p.continuing then p.limit-1 else 1

def Final (p : Program) (t : State) : Prop :=
  t.x = ticks p ∧ t.y = 0 ∧ t.caught.length = faults p ∧
    ∀ v ∈ t.caught, v = num p.payload

theorem reaches {p : Program} (lo : 2 ≤ p.limit) (hi : p.limit ≤ 2^53) :
    ∃ t, Call p (ticks p) {} t ∧ Final p t := by
  cases go : p.continuing with
  | false =>
    have run := one_break (s := {}) hi lo go
    rw [ticks,go]
    refine ⟨_,⟨_,_,run,close_break p,.fallbackValue⟩,?_⟩
    unfold Final ticks faults
    rw [go]
    exact ⟨rfl,rfl,rfl,fun v hit => List.mem_singleton.mp hit⟩
  | true =>
    have back : p.limit-1+1 = p.limit := Nat.sub_add_cancel (Nat.le_trans (by decide) lo)
    have count : 1+(p.limit-1) = p.limit := by rw [Nat.add_comm,back]
    have run := run_continue (s := {}) (p.limit-1) hi count go
    obtain ⟨x,y,len,all⟩ := state_eq p (p.limit-1) {}
    rw [back] at run
    rw [ticks,go]
    refine ⟨_,⟨_,_,run,.returned,.returned⟩,?_⟩
    unfold Final ticks faults
    rw [go]
    refine ⟨x.trans count,y,len.trans (Nat.zero_add _),?_⟩
    exact fun v hit => (all v hit).resolve_right (List.not_mem_nil)

theorem exact_cost {p : Program} (lo : 2 ≤ p.limit) (hi : p.limit ≤ 2^53) (fuel : Nat) :
    (∃ t, invoke p fuel {} = some (.ok .undef,t) ∧ Final p t) ↔ ticks p ≤ fuel := by
  obtain ⟨t,call,result⟩ := reaches lo hi
  constructor
  · rintro ⟨u,done,_⟩
    by_cases enough : ticks p ≤ fuel
    · exact enough
    · rw [call.exact,ite_eq_right enough] at done
      cases done
  · intro enough
    exact ⟨_,by rw [call.exact,ite_eq_left enough],result⟩

end JsProof.Test262.JumpCatch
