import Test262IntlPluralPropertiesRealm
import Test262IntlPluralPropertiesRead
import Test262Reflexivity

/-!
Script-level result under the alias-free default locale envelope. Both constructions succeed for every admissible default and every choice of unobserved fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralProperties
open Values Objects


open Objects.Intl
open PrototypeTaint (Default accepted recognized Matcher emptyResolution)
open ResultTable (Payload)
open Options (ascii)

def expected := order.map fun k => (ascii k.name,(k.expects []).isSome)
def verify (p : Program) := decide (p.probes = expected)

structure Passed (p : Program) : Prop where
  checks : p.probes = expected
  cardinal : defaultText "type" "cardinal" = GeneratorMeta.str "cardinal"
  standard : defaultText "notation" "standard" = Options.Record.string OptionsProjected.Field.notation.fallback
  digits : Digits.Evaluated ({} : Digits.Input) .decimal (.ok (PluralOrder.Cell.parts .blank))
  locale : ∀ s, accepted s = true → Default s
  resolved : ∀ (s : Text) (m : Matcher), PrototypeTaint.resolve m false s [] = s
  tested : ∀ s, accepted s = true → ∀ left right : Payload, Executed s left right

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨of_decide_eq_true ok,rfl,rfl,Digits.evaluated rfl,fun _ => recognized,
    fun s m => emptyResolution m false s,fun _ good => executed (recognized good)⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlPluralProperties
