import Test262ProxyPrototypeFacts
import Test262ProxyPrototypeStable

/-! Stateful Object.prototype.isPrototypeOf after the argument and
receiver object checks. Each hop invokes [[GetPrototypeOf]], including
proxy validation, and consumes its post-state and observable events. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyLineage
open Objects ProxyPrototype
open GeneratorMeta (flag unpack)

inductive Walked (goal : ObjectId) : Nat → World → ObjectId → Action → Prop where
  | abrupt : Executed s i .get (.abrupt error,es,t) →
      Walked goal (n+1) s i (.abrupt error,es,t)
  | hit : Executed s i .get (.normal (.object goal),es,t) →
      Walked goal (n+1) s i (prepend es (ok t (flag true)))
  | stop : Executed s i .get (.normal (.primitive .null),es,t) →
      Walked goal (n+1) s i (prepend es (ok t (flag false)))
  | more : Executed s i .get (.normal (.object j),es,t) → j ≠ goal →
      Walked goal n t j out → Walked goal (n+1) s i (prepend es out)

variable {goal i fuel : Nat} {s : World} {out : Action}

theorem Walked.run (steps : Walked goal fuel s i out) :
    walk goal fuel s i = some out := by
  induction steps with
  | abrupt hit => exact instance_abrupt (runMethod_iff.mpr hit)
  | hit hit => exact instance_hit (runMethod_iff.mpr hit)
  | stop hit => exact instance_end (runMethod_iff.mpr hit)
  | more hit other _ ih => exact instance_step (runMethod_iff.mpr hit) other ih

theorem walk_iff : walk goal fuel s i = some out ↔ Walked goal fuel s i out := by
  refine ⟨?_, Walked.run⟩
  induction fuel generalizing s i out with
  | zero => intro h; cases h
  | succ n ih =>
    intro h
    rw [walk] at h
    obtain ⟨⟨response,es,t⟩,ran,h⟩ := unpack h
    cases response with
    | abrupt error =>
      cases h
      exact .abrupt (runMethod_iff.mp ran)
    | normal v =>
      rw [proceed] at h
      obtain ⟨next,step,done⟩ := unpack h
      cases done
      cases v with
      | symbol => cases step
      | primitive x =>
        cases x <;> cases step
        exact .stop (runMethod_iff.mp ran)
      | object j =>
        dsimp only [asProto,Bind.bind,Option.bind] at step
        cases same : (j == goal) with
        | true =>
          have eq := Nat.eq_of_beq_eq_true same
          rw [ite_eq_left same] at step
          cases step
          rw [eq] at ran
          exact .hit (runMethod_iff.mp ran)
        | false =>
          have diff : (j == goal) ≠ true := by rw [same]; intro bad; cases bad
          rw [ite_eq_right diff] at step
          exact .more (runMethod_iff.mp ran)
            (fun e => diff (by rw [e]; exact Nat.beq_refl _)) (ih step)

theorem Walked.deterministic {other} (first : Walked goal fuel s i out)
    (second : Walked goal fuel s i other) : out = other :=
  Option.some.inj (first.run.symm.trans second.run)

theorem Walked.extend (steps : Walked goal fuel s i out) (n : Nat) :
    Walked goal (fuel+n) s i out := walk_iff.mp (walk_more steps.run n)

end JsProof.Test262.ProxyLineage
