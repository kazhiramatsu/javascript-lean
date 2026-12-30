import Test262IntlOptionBoxRead
import Test262IntlOptionBoxText
import ObjectIntlOptionBoxMatching
import ObjectIntlOptionBoxInherited

/-!
The comparison applies to every stable selection policy, including
omissions on the date result. The inherited route checks actual
getter resolution and the String calls within the assertion messages.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptionBox
open Values Objects


open Intl.OptionBox

def verify : Program → Bool
  | .pair f => (Intl.Options.keys f.service).all vacant
  | .inherited _ => Roster == [Specimen.truth,.text,.seven,.symbol]

def Passed : Program → Prop
  | .pair f =>
      (∀ p ∈ Read.pairs, PairedOptions f p) ∧
      ∀ h, Intl.LocaleEntry.prepare ops h (.primitive .null) = some (.typeError,h)
  | .inherited b =>
      (b = true → ∀ call, Properties.DefinesMany ⟨call,noFunctions⟩ base 2 0 7
        (.normal (.object 0),realm b)) ∧
      (∀ n s, codec.number n = some s → NumberText.render n = some s) ∧
      ∀ p ∈ Roster, ∀ id, (∃ s, Shown id p s) ∧
        ∀ d, Relative b d id p

theorem verified {p : Program} (_ok : verify p = true) : Passed p := by
  cases p with
  | pair f => exact ⟨fun p _ => paired f p, Intl.OptionBox.null⟩
  | inherited b =>
    exact ⟨fun eq call => eq.symm ▸ installs call,(fun _ _ => exactNumbers),
      fun p mem id => ⟨shown id p mem,fun d => relative b d id p⟩⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlOptionBox
