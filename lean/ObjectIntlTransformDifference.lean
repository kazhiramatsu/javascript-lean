import ObjectIntlTransformCanonical

/-!
For a leading transform extension, a successful invocation satisfies
the separated first-field rule. A negative result for the joined reading
is a contradiction of that reading and survives independently of CLDR data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Transform
open Values (Text)
open TagOrder (Parts)

theorem location {s : Text} {xs : Parts} (only : (Language.parts s).2 = [116]::xs) :
    (TagOrder.prepare s).2 = [116]::xs := by
  dsimp only [TagOrder.prepare,LanguageId.parse]
  rw [only]
  rfl

theorem Normal.required {s t service} (ok : Normal service s t) : Required .separated s := by
  refine ⟨ok.spelling.necessary,?_⟩
  intro xs loc
  obtain ⟨ys,_,seen,known,_,matched,_⟩ := ok.extension
  rw [location loc] at seen
  cases seen
  rw [all_fields known]; exact matched

theorem disagreement {s t} (actual : Success s t) (bad : reject .joined s = true) :
    Required .separated s ∧ ¬ Required .joined s :=
  ⟨actual.current.required,rejected bad⟩

end JsProof.Objects.Intl.Transform
