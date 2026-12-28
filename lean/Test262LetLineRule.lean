import Test262IfChoiceRule

/-!
Edition 16 §14.13.4. Extend the incoming label set for the evaluated item. The label step itself changes no state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFlow
open GeneratorMeta (unpack repack)
variable {S V : Type}

/-- A label consumes just its own break completion. The value slot survives,
including when it is genuinely empty. -/
def closeLabel (name : String) : Result V → Result V
  | .stop (some target) v =>
    if target = name then .normal v else .stop (some target) v
  | r => r

inductive ClosedLabel (name : String) : Result V → Result V → Prop where
  | accepted : ClosedLabel name (.stop (some name) v) (.normal v)
  | passed : target ≠ some name → ClosedLabel name (.stop target v) (.stop target v)
  | normal : ClosedLabel name (.normal x) (.normal x)
  | thrown : ClosedLabel name (.thrown x) (.thrown x)
  | returned : ClosedLabel name (.returned x) (.returned x)
  | next : ClosedLabel name (.next target x) (.next target x)

variable {name : String} {r u : Result V}

theorem closeLabel_iff : closeLabel name r = u ↔ ClosedLabel name r u := by
  constructor
  · rintro rfl
    cases r with
    | stop target v =>
      cases target with
      | none => exact .passed (by intro h;cases h)
      | some target =>
        by_cases h : target = name
        · subst target
          rw [closeLabel,ite_eq_left rfl]
          exact .accepted
        · rw [closeLabel,ite_eq_right h]
          exact .passed (fun eq => h (Option.some.inj eq))
    | normal => exact .normal
    | thrown => exact .thrown
    | returned => exact .returned
    | next => exact .next
  · intro hit
    cases hit with
    | accepted => rw [closeLabel,ite_eq_left rfl]
    | passed bad =>
      rename_i target _
      cases target with
      | none => rfl
      | some t => rw [closeLabel,ite_eq_right (show t ≠ name from fun h => bad (congrArg some h))]
    | _ => rfl

abbrev LabelledAction (S V : Type) := List String → Action S V

def withLabel (name : String) (item : LabelledAction S V) : LabelledAction S V :=
  fun labels s => do
    let (answer,t) ← item (labels ++ [name]) s
    pure (closeLabel name answer,t)

theorem labelled_iff {item : LabelledAction S V} {labels s t} :
    withLabel name item labels s = some (u,t) ↔
      ∃ v, item (labels ++ [name]) s = some (v,t) ∧ ClosedLabel name v u := by
  constructor
  · intro hit
    obtain ⟨⟨v,w⟩,ran,eq⟩ := unpack hit
    cases eq
    exact ⟨_,ran,closeLabel_iff.mp rfl⟩
  · rintro ⟨v,ran,ok⟩
    rw [← closeLabel_iff.mpr ok]
    exact repack ran rfl

theorem break_closed {item : LabelledAction S V} {labels s t x}
    (ok : item (labels ++ [name]) s = some (.stop (some name) x,t)) :
    withLabel name item labels s = some (.normal x,t) :=
  labelled_iff.mpr ⟨_,ok,.accepted⟩

theorem continuing {item : LabelledAction S V} {labels s t target x}
    (ok : item (labels ++ [name]) s = some (.next target x,t)) :
    withLabel name item labels s = some (.next target x,t) :=
  labelled_iff.mpr ⟨_,ok,.next⟩

end JsProof.Test262.TryFlow
