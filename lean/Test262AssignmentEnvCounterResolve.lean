import Test262AssignmentEnv

/-!
Counterfactual only. Retain the original resolution and RHS effects.
Resolve a second time and write the result through the new binding.
This is separate from the assignment rule used by AssignmentEnv.Pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnvCounter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open AssignmentEnv
open ObjectBox (World State)
open Objects.Compound.Env (Record Resolves)
open JsProof.Test262.Runtime (Lexeme)
open ProtoRealm.Read (take)
open ProxyOrigin.Read (stringKey)

def again (p : Plan) : Option World := do
  let h ← p.choose p.start p.before
  let t ← p.step.run h
  guard (decide (p.before ≠ p.later))
  let other ← p.choose t p.later
  let (.normal (),u) ← Objects.Compound.Env.write ctx other p.later p.result | none
  return u

def Redirected (p : Plan) (u : World) : Prop :=
  ∃ h t other, Resolves ctx p.start p.scope (.normal (some p.before),h) ∧
    p.step.Done h t ∧ p.before ≠ p.later ∧
    Resolves ctx t p.scope (.normal (some p.later),other) ∧
    Objects.Compound.Env.write ctx other p.later p.result = some (.normal (),u)

variable {p : Plan} {u : World}

theorem again_iff : again p = some u ↔ Redirected p u := by
  unfold again
  constructor
  · intro ok
    obtain ⟨h,first,ok⟩ := unpack ok
    obtain ⟨t,effect,ok⟩ := unpack ok
    obtain ⟨_,distinct,ok⟩ := unpack ok
    obtain ⟨other,second,ok⟩ := unpack ok
    obtain ⟨⟨status,_⟩,put,done⟩ := unpack ok
    cases status <;> try cases done
    exact ⟨h,t,other,choose_iff.mp first,effect_iff.mp effect,
      of_decide_eq_true (guarded distinct),choose_iff.mp second,put⟩
  · rintro ⟨h,t,other,first,effect,distinct,second,put⟩
    have check : (guard (decide (p.before ≠ p.later)) : Option Unit) = some () := by
      rw [decide_eq_true distinct];rfl
    exact repack (choose_iff.mpr first) (repack (effect_iff.mpr effect)
      (repack check (repack (choose_iff.mpr second) (repack put rfl))))

theorem same_rhs {s : World} (original : p.Saved s) (alternative : Redirected p u) :
    ∃ h t other, Resolves ctx p.start p.scope (.normal (some p.before),h) ∧ p.step.Done h t ∧
      Resolves ctx t p.scope (.normal (some p.later),other) ∧ p.before ≠ p.later ∧
      Objects.Compound.Env.write ctx t p.before p.result = some (.normal (),s) ∧
      Objects.Compound.Env.write ctx other p.later p.result = some (.normal (),u) := by
  obtain ⟨h,t,_,first,effect,diff,_,old⟩ := original
  obtain ⟨_,_,other,lhs,rhs,_,later,new⟩ := alternative
  cases Option.some.inj ((choose_iff.mpr first).symm.trans (choose_iff.mpr lhs))
  cases Option.some.inj ((effect_iff.mpr effect).symm.trans (effect_iff.mpr rhs))
  exact ⟨h,t,other,first,effect,later,diff,old,new⟩
end JsProof.Test262.AssignmentEnvCounter
