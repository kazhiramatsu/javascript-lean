import Test262IntlDisplayExtraRead
import ObjectIntlDisplayExtraRead
import Test262IntlDisplayRealm
import ObjectIntlCanonicalTag

/-!
Construction follows both identity assertions even in the presence of hostile getters with nearly matching names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplayExtra
open Values Objects


open Intl.DisplayExtra (valid Ready ready)
open IntlDisplay (Instance available instanceOf)
open Intl.Options (ascii)

def verify (p : Program) := available .display && valid p

structure Passed (p : Program) : Prop where
  tag : Intl.Canonical.Admitted (ascii "en") (ascii "en")
  options : Ready p
  object : Instance .display

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  exact ⟨Intl.Canonical.accepted rfl,ready ok.2,instanceOf ok.1⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlDisplayExtra
