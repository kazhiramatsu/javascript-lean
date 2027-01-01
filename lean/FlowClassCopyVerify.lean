import FlowClassCopyObserve

/-! Reflect the profile's verifyProperty helper. The test has no
    restoration option, so the property is absent after verification.
    The intermediate trial and restoration are separate VM writes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CopyScripts.CopyFlow
open Values (Text Number)
open Objects (Key ObjectId Descriptor Object)
open Flow (Runs)
open Flow.Linear (effect machine expansion sequence runs_iff effect_of_implements)

variable {h t : Realm} {i : ObjectId}

def probe (i : ObjectId) (o : Object) (k : Key) (old sample : V) : Command Unit :=
  .read fun s =>
  let changed := o.put k (.fresh sample)
  .write (s.setNode i changed) (.read fun t =>
    let restored := changed.put k (.fresh old)
    .write (t.setNode i restored) (.read fun u =>
      .write (u.setNode i (restored.erase k)) (.done ())))

def verify (i : ObjectId) (name : Text) (old sample : V) : Command Unit :=
  .read fun s =>
    Flow.Linear.fetch (s.node i) fun o =>
      if o.own (.string name) = some (.fresh old) then probe i o (.string name) old sample
      else .blocked "descriptor mismatch"

theorem verify_effect (i name old sample s) : effect (verify i name old sample) s =
    (CopyScripts.verify s i name old sample).map unitAt := by
  rw [verify,effect,Flow.Linear.lookup,CopyScripts.verify]
  cases s.node i with
  | none => rfl
  | some o =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    by_cases ok : o.own (.string name) = some (.fresh old)
    · rw [ite_eq_left ok,ite_eq_left ok]; rfl
    · rw [ite_eq_right ok,ite_eq_right ok]; rfl

theorem verified {name old sample} (ran : Runs machine (verify i name old sample) h () t) :
    Probed callbacks h i (.string name) old sample t :=
  verify_sound callbacks ((after_iff (verify_effect ..)).mp ran)

theorem removed {name old sample} (ran : Runs machine (verify i name old sample) h () t) :
    t.extra = h.extra ∧ (∀ j, j ≠ i → t.node j = h.node j) ∧
    ∃ before final, h.node i = some before ∧ t.node i = some final ∧
      final.own (.string name) = none ∧
      ∀ q, q ≠ .string name → final.own q = before.own q :=
  verify_frame ((after_iff (verify_effect ..)).mp ran)

end JsProof.Test262.CopyScripts.CopyFlow
