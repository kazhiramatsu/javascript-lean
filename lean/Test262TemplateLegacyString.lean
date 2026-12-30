import Test262TemplateLegacyStringModel
import Test262Source

/-! A non-strict Script with a single assertion and no other effects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemplateLegacyString
open Values (Text)
open GeneratorMeta (unpack repack)
open AnnexProperty (allowed permit)
open Objects (Heap)
open StringLegacy (Digits ReadDigits decode decode_iff Decoded)
open TemplateValues (Segment Section sectionText section_iff)

def Pass (strict : Bool) (source : String) : Prop :=
  strict = false ∧ ∃ h body p, source = script strict (h ++ body) ∧
    headerOK h = true ∧ Parsed body p ∧ Verified p

theorem pass_sloppy {raw h body p} (bind : raw = h ++ body) (header : headerOK h = true)
    (parsed : read body = some p) (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,h,body,p,congrArg (script false) bind,header,read_iff.mp parsed,verified ok⟩

theorem strict_impossible (source : String) : ¬Pass true source := by
  rintro ⟨no,_⟩;cases no

theorem strict_refused {body p} (ok : Parsed body p) (holds : Verified p) {q : Program}
    (also : Parsed body q) : ∀ s, ¬Decoded true q.digits s := by
  have eq := Option.some.inj ((read_iff.mpr also).symm.trans (read_iff.mpr ok))
  subst q
  intro s strict
  have result := decode_iff.mpr strict
  rw [holds.strictError] at result
  cases result

end JsProof.Test262.TemplateLegacyString
