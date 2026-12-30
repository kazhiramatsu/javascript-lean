import Test262RegExpContextRun
import Test262Reflexivity

/-!
The empty non-capturing pattern in the pinned testIntl helper. The
existing RegExp engine must select a hit at zero on the empty string.
This is stronger than merely resetting a synthetic legacy state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacyMatch
open Values Objects


open Objects.RegExpCore (Hit)
open JsProof.Test262.RegExpContext (literal)

def matched := Hit.mk (Objects.RegExpCore.initial 0 []) (Objects.RegExpCore.initial 0 [])

def test (src : RegExpContext.Literal) : RegExpContext.Program :=
  ⟨src,⟨.test,.text [],.same (.flag true)⟩⟩

def Ran : Prop :=
  ∃ p, literal "/(?:)/" = some p ∧ p.rule.count = 0 ∧
    p.rule.Selected [] (Number.ofNat 0) (some matched) ∧
    RegExpContext.Verified (test p)

def emptyRule := (literal "/(?:)/").get (by kernel_rfl)

theorem ran : Ran := by
  refine ⟨emptyRule,?_,?_,?_,?_⟩
  · kernel_rfl
  · kernel_rfl
  · apply Objects.RegExpContext.search_iff.mp;kernel_rfl
  · apply RegExpContext.verified;kernel_rfl

end JsProof.Test262.IntlLegacyMatch
