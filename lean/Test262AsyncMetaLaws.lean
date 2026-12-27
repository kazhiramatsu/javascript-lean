import Test262AsyncMetaBody

/-!
The common generator relation checks every command and records the
ordinary heap after each operation. A separate terminal loop must receive
the actual identity method. The theorem for this method quantifies over
all JS values, including primitive, nullish, object and symbol receivers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncMeta
open GeneratorMeta (World V Command Ran Event)
open Objects

theorem exact_receiver (v : V) : callSelf (.object identityMethod) v = some v := rfl

theorem same_receivers (vs : List V) : compareAll (.object identityMethod) vs = true := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    rw [compareAll,exact_receiver]
    change (Properties.same x x && compareAll (.object identityMethod) xs) = true
    rw [(Properties.same_iff _ _).mpr rfl,ih]
    rfl

theorem inputs_count (xs : List Input) (s : World) :
    (inputs s xs).1.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg Nat.succ (ih (x.allocate s).2)

def ObservedLoop (s : World) : Option (List Input) → Prop
  | none => True
  | some xs =>
    xs ≠ [] ∧ s.read loopBinding = some (.object identityMethod) ∧
    (inputs s xs).1.length = xs.length ∧
    ∀ v : V, callSelf (.object identityMethod) v = some v

theorem loop_iff (s : World) (receivers : Option (List Input)) :
    loopCheck s receivers = true ↔ ObservedLoop s receivers := by
  cases receivers with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some xs =>
    cases xs with
    | nil =>
      constructor
      · intro h
        rw [loopCheck] at h
        cases e : s.read loopBinding <;> rw [e] at h <;> cases h
      · intro h; exact False.elim (h.1 rfl)
    | cons x xs =>
      constructor
      · intro h
        rw [loopCheck] at h
        cases e : s.read loopBinding with
        | none => rw [e] at h; cases h
        | some f =>
          rw [e] at h
          change compareAll f ((x.allocate s).1 :: (inputs (x.allocate s).2 xs).1) = true at h
          by_cases hit : f = .object identityMethod
          · subst f; exact ⟨(by intro bad; cases bad),e,inputs_count ..,exact_receiver⟩
          · have miss : callSelf f (x.allocate s).1 = none := by
              simp only [callSelf,hit,ite_false]
            rw [compareAll,miss] at h; cases h
      · intro h
        rw [loopCheck,h.2.1]
        exact same_receivers _

def Success (p : Program) (policy : Policy) : Prop :=
  p.policy = policy ∧ p.observes = true ∧
  ∃ es t, Ran (initial policy.helpers) p.commands (es,t) ∧
    es.length = (p.commands.filter Command.observes).length ∧ ObservedLoop t p.loop

theorem check_iff {p : Program} {policy} : p.check policy = true ↔ Success p policy := by
  rw [Program.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨rfl,observes⟩,ok⟩
    cases e : p.run with
    | none => rw [e] at ok; cases ok
    | some pair =>
      obtain ⟨es,t⟩ := pair
      rw [e] at ok
      have ran := GeneratorMeta.execute_iff.mp e
      exact ⟨rfl,observes,es,t,ran,ran.count,(loop_iff t _).mp ok⟩
  · rintro ⟨rfl,observes,es,t,ran,_,loop⟩
    refine ⟨⟨rfl,observes⟩,?_⟩
    rw [Program.run,GeneratorMeta.execute_iff.mpr ran]
    exact (loop_iff _ _).mpr loop

theorem unique {p : Program} {policy} (ok : Success p policy) :
    ∃ out, p.run = some out ∧
      ∀ other, Ran (initial policy.helpers) p.commands other → other = out := by
  obtain ⟨rfl,_,es,t,ran,_⟩ := ok
  refine ⟨(es,t),GeneratorMeta.execute_iff.mpr ran,?_⟩
  intro other h
  exact Option.some.inj ((GeneratorMeta.execute_iff.mpr h).symm.trans
    (GeneratorMeta.execute_iff.mpr ran))

theorem separated {p : Program} {a b : Policy}
    (ok : p.check a = true) (different : a ≠ b) : p.check b = false := by
  cases other : p.check b with
  | false => rfl
  | true => exact False.elim (different ((check_iff.mp ok).1.symm.trans (check_iff.mp other).1))

end JsProof.Test262.AsyncMeta
