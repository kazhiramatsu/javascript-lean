import Test262FunctionMembershipLoopsRemainder

/-! Every script iteration starts at its exact prototype, true counter and false counter. The same judgment covers arbitrary representable positions satisfying a < b < limit. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

theorem step {a b i : Nat} (lt : a < b) (small : b ≤ 2^53) (enough : i+1 ≤ 2^53) :
    Body a b i (history a b i) (history a b (i+1)) := by
  have j := Nat.le_trans (Nat.le_succ i) enough
  refine ⟨same_iff j (Nat.le_trans (Nat.le_of_lt lt) small),same_iff j small,?_⟩
  rcases Nat.lt_trichotomy i a with early | atA | during
  · have ib := Nat.lt_trans early lt
    rw [history,ite_eq_left (Nat.le_of_lt early),history,ite_eq_left (Nat.succ_le_of_lt early)]
    exact ⟨linked,false,.steady (Nat.ne_of_lt early) (Nat.ne_of_lt ib),
      routes.2.2.2.1,.no (CountedLoop.exact_increment enough)⟩
  · subst i
    rw [history,ite_eq_left (Nat.le_refl a),history,ite_eq_right (Nat.not_succ_le_self a),
      ite_eq_left (Nat.succ_le_of_lt lt),Nat.succ_sub (Nat.le_refl a),Nat.sub_self]
    exact ⟨hooked,true,.add rfl (Nat.ne_of_lt lt) installation.1,routes.2.2.2.2.1,
      .yes (CountedLoop.exact_increment (by decide))⟩
  · have miss : ¬ i+1 ≤ a := Nat.not_le.mpr (Nat.lt_succ_of_lt during)
    rw [history,ite_eq_right (Nat.not_le.mpr during),history,ite_eq_right miss]
    rcases Nat.lt_trichotomy i b with middle | atB | late
    · rw [ite_eq_left (Nat.le_of_lt middle),ite_eq_left (Nat.succ_le_of_lt middle),
        Nat.succ_sub (Nat.le_of_lt during)]
      have fits := Nat.le_trans (Nat.succ_le_succ (Nat.sub_le i a)) enough
      exact ⟨hooked,true,.steady (Nat.ne_of_gt during) (Nat.ne_of_lt middle),
        routes.2.2.2.2.1,.yes (CountedLoop.exact_increment fits)⟩
    · subst i
      rw [ite_eq_left (Nat.le_refl b),ite_eq_right (Nat.not_succ_le_self b),
        Nat.succ_sub (Nat.le_refl b),Nat.sub_self]
      exact ⟨reset,false,.restore (Nat.ne_of_gt during) rfl installation.2,
        routes.2.2.2.2.2,.no (CountedLoop.exact_increment (Nat.le_trans lt small))⟩
    · rw [ite_eq_right (Nat.not_le.mpr late),
        ite_eq_right (Nat.not_le.mpr (Nat.lt_succ_of_lt late)),
        Nat.succ_sub (Nat.le_of_lt late),Nat.add_succ]
      have fits := Nat.le_trans (Nat.succ_le_succ (exit_no (Nat.le_of_lt lt)
        (Nat.le_of_lt late))) enough
      exact ⟨reset,false,.steady (Nat.ne_of_gt during) (Nat.ne_of_gt late),
        routes.2.2.2.2.2,.no (CountedLoop.exact_increment fits)⟩

theorem phases {a b n : Nat} (first : a < b) (second : b < n) (small : n ≤ 2^53) :
    Runs n (Body a b) 0 ⟨linked,0,0⟩ ⟨reset,b-a,a+(n-b)⟩ := by
  have bound := Nat.le_trans (Nat.le_of_lt second) small
  have result := visits (body:=Body a b) small (history a b)
    (fun _ hi => step first bound (Nat.le_trans (Nat.succ_le_of_lt hi) small))
  rw [history,ite_eq_left (Nat.zero_le a),history,
    ite_eq_right (Nat.not_le.mpr (Nat.lt_trans first second)),ite_eq_right (Nat.not_le.mpr second)]
    at result
  exact result

end JsProof.Test262.FunctionMembershipLoops
