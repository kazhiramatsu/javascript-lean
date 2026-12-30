import Test262IntlPlainSpecialRead
import Test262IntlPlainSpecialLoop
import Test262Reflexivity
import Test262Source

/-!
Bind all constructor, conversion and assertion operations to both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainSpecial
open Values Objects


def verify : Program → Bool
  | .regex raw messages => Strings.allowed raw && decide (messages.length = 6) && Intl.PlainSpecial.check raw
  | .coercion b => b.check

def Passed : Program → Prop
  | .regex raw messages =>
    Text.Representable raw ∧ messages.length = 6 ∧ Intl.PlainSpecial.Verified raw
  | .coercion b => b.Passed

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases p with
  | regex s ms =>
    obtain ⟨⟨well,num⟩,yes⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    exact ⟨Strings.allowed_iff.mp well,of_decide_eq_true num,Intl.PlainSpecial.verified yes⟩
  | coercion b => exact loop ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlPlainSpecial
