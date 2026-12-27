import Test262SpeciesEditProperty

/-! Diagnostics for negative controls. A method TypeError requires
a genuine method trace ending in TypeError. Helper rejection requires
a normal method result and a failed final verification. Neither result
is inferred from failure of the parser or of the method evaluator. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesEditProperties
open Objects
open SpeciesProperties (verify verify_iff)

inductive Verdict where
  | accepted
  | typeError
  | helperRejected
  deriving DecidableEq, Repr

def methodError (p : Program) : Option Realm := do
  let (plan,h) ← p.prepare
  let (.typeError,t) ← plan.run h | none
  return t

def Throws (p : Program) (t : Realm) : Prop :=
  ∃ plan h, p.prepare = some (plan,h) ∧ Applied plan h (.typeError,t)

def verdict (p : Program) : Option Verdict := do
  guard (valid p)
  if let some h := result p then
    if (verify h p.result p.expected).isSome then return .accepted
    return .helperRejected
  let _ ← methodError p
  return .typeError

variable {p : Program} {t : Realm}

theorem method_error_iff : methodError p = some t ↔ Throws p t := by
  constructor
  · intro ok
    obtain ⟨⟨plan,h⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tag,u⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
    cases tag with
    | typeError => cases eq; exact ⟨_,_,ready,run_iff.mp ran⟩
    | _ => cases eq
  · rintro ⟨plan,h,ready,ran⟩
    exact Assign.bind_some_iff.mpr ⟨_,ready,Assign.bind_some_iff.mpr ⟨_,run_iff.mpr ran,rfl⟩⟩

theorem Throws.before_helper (failed : Throws p t) : result p = none := by
  obtain ⟨plan,h,ready,ran⟩ := failed
  rw [result,ready]
  dsimp only [Bind.bind,Option.bind]
  rw [run_iff.mpr ran]

theorem type_error_iff : verdict p = some .typeError ↔ valid p = true ∧ ∃ t, Throws p t := by
  constructor
  · intro ok
    obtain ⟨closed,rest⟩ := DescriptorScripts.guard_then.mp ok
    cases seen : result p with
    | some h =>
      rw [seen] at rest
      dsimp only at rest
      cases found : verify h p.result p.expected <;> rw [found] at rest <;> cases rest
    | none =>
      rw [seen] at rest
      obtain ⟨_,err,_⟩ := Assign.bind_some_iff.mp rest
      exact ⟨closed,_,method_error_iff.mp err⟩
  · rintro ⟨closed,t,failed⟩
    refine DescriptorScripts.guard_then.mpr ⟨closed,?_⟩
    rw [failed.before_helper,method_error_iff.mpr failed]
    rfl

theorem helper_iff : verdict p = some .helperRejected ↔
    valid p = true ∧ ∃ h, Returns p h ∧ verify h p.result p.expected = none := by
  constructor
  · intro ok
    obtain ⟨closed,rest⟩ := DescriptorScripts.guard_then.mp ok
    cases seen : result p with
    | some h =>
      rw [seen] at rest
      dsimp only at rest
      cases found : verify h p.result p.expected with
      | none => exact ⟨closed,_,result_iff.mp seen,found⟩
      | some => rw [found] at rest;cases rest
    | none =>
      rw [seen] at rest
      obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
  · rintro ⟨closed,h,ran,rejected⟩
    refine DescriptorScripts.guard_then.mpr ⟨closed,?_⟩
    rw [result_iff.mpr ran]
    dsimp only
    rw [rejected]
    rfl

theorem accepted_iff : verdict p = some .accepted ↔ check p = true := by
  constructor
  · intro ok
    obtain ⟨closed,rest⟩ := DescriptorScripts.guard_then.mp ok
    cases seen : result p with
    | some h =>
      rw [seen] at rest
      dsimp only at rest
      cases found : verify h p.result p.expected with
      | none => rw [found] at rest;cases rest
      | some t => exact check_iff.mpr ⟨closed,t,h,result_iff.mp seen,verify_iff.mp found⟩
    | none =>
      rw [seen] at rest
      obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
  · intro good
    obtain ⟨closed,t,h,ran,verified⟩ := check_iff.mp good
    refine DescriptorScripts.guard_then.mpr ⟨closed,?_⟩
    rw [result_iff.mpr ran]
    dsimp only
    rw [verify_iff.mpr verified]
    rfl

end JsProof.Test262.SpeciesEditProperties
