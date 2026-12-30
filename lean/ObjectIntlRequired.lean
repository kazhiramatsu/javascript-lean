import ObjectIntlRecordRead

/-!
The missing options and missing type errors occur at different stages.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options
namespace Required

def site : Site := ⟨.display,false⟩
abbrev Store := Heap Unit
def beforeType (b : Record.Bag) : Option (Outcome Unit Value) := do
  let _ ← Record.run .display b ["localeMatcher","style"]
  let out ← get Coercion.reject (Record.initial b) 1 (field "type") (.object 1) 2
  out.bind fun v h => if v = .undef then some (.typeError,h) else none

theorem typeRequired {b : Record.Bag} (ok : Record.missingType b = true) :
    beforeType b = some (.typeError,Record.initial b) := by
  have hit := Record.fetched b "type" Coercion.reject
  rw [Record.missingType,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [ok.2] at hit
  rw [beforeType,get_iff.mp hit]
  cases e : Record.run .display b ["localeMatcher","style"] with
  | none => rw [e] at ok; cases ok.1
  | some _ => rfl

structure Prefix : Prop where
  noOptions : ∀ box (h : Store), site.prepare box h .undef = some ⟨.typeError,h,[]⟩
  empty : beforeType [] = some (.typeError,Record.initial [])
  explicit : beforeType [("type",.undef)] = some (.typeError,Record.initial [("type",.undef)])

theorem prior : Prefix :=
  ⟨fun box h => site.denied rfl box h,typeRequired rfl,typeRequired rfl⟩


end Required

end JsProof.Objects.Intl.Options
