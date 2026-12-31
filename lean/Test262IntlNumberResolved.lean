import Test262IntlNumberResolvedRealm
import Test262IntlNumberResolvedRead
import Test262Reflexivity

/-!
Script-level conclusions under the alias-free locale envelope, a
latn resolved numbering system and latn present in the pinned helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberResolved
open Values Objects


open Objects.Intl
open PrototypeTaint (Default accepted recognized Matcher emptyResolution)
open ResultTable (Payload)
open Options (ascii)

open IntlPluralProperties (member member_iff defaultText)

/-- The pinned testIntl helper checks indexOf against the CLDR list,
then excludes reserved algorithmic choices. Only latin availability
is needed, never a particular order or the entire CLDR catalog. -/
def excluded : List Text := ["finance","native","traditio"].map ascii
def validSystem (all : List Text) (system : Text) :=
  member system all && !(member system excluded)

theorem latin {all : List Text} (hit : ascii "latn" ∈ all) :
    validSystem all (ascii "latn") = true := by
  rw [validSystem,member_iff.mpr hit]
  rfl

def expected := order.map fun k => (ascii k.name,(k.expects []).isSome)
def verify (p : Program) := decide (p.probes = expected)

structure Passed (p : Program) : Prop where
  checks : p.probes = expected
  decimal : defaultText "style" "decimal" = GeneratorMeta.str "decimal"
  standard : defaultText "notation" "standard" = GeneratorMeta.str "standard"
  grouping : defaultText "useGrouping" "auto" = GeneratorMeta.str "auto"
  system : ∀ xs, ascii "latn" ∈ xs → validSystem xs (ascii "latn") = true
  digits : Digits.Evaluated ({} : Digits.Input) .decimal (.ok (PluralOrder.Cell.parts .blank))
  locale : ∀ s, accepted s = true → Default s
  resolved : ∀ (s : Text) (m : Matcher), PrototypeTaint.resolve m false s [] = s
  tested : ∀ s, accepted s = true → ∀ left right : Payload, Executed s left right

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨of_decide_eq_true ok,rfl,rfl,rfl,fun _ => latin,Digits.evaluated rfl,fun _ => recognized,
    fun s m => emptyResolution m false s,fun _ good => executed (recognized good)⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩

end JsProof.Test262.IntlNumberResolved
