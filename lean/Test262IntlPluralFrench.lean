import ObjectIntlCanonicalList
import Test262Source
import Test262IntlPluralFrenchRead
import Test262IntlPluralFrenchNumbers
import Test262Reflexivity

/-!
Conditional French select comparisons projected at both receiver identities. Each source row runs the standard call before the compact call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralFrench
open Values Objects


open Intl.PluralFrench

def Row.matches (r : Row) :=
  decide (label false r.term = r.standard) && decide (label true r.term = r.compact)

def verify (p : Program) := decide (p.map Row.term = terms) && p.all Row.matches

structure Passed (p : Program) : Prop where
  language : Intl.Canonical.collect [] [Intl.Options.ascii "fr"] = some [Intl.Options.ascii "fr"]
  nonempty : Matches cldr
  inputs : p.map Row.term = terms
  comparisons : ∀ row ∈ p, Observed false row.term row.standard ∧ Observed true row.term row.compact

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,checked_all] at ok
  refine ⟨by kernel_rfl,supported,ok.1,?_⟩
  intro r hit
  have evidence := ok.2 r hit
  rw [Row.matches,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at evidence
  rw [← evidence.1,← evidence.2]
  exact ⟨observed _ _,observed _ _⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlPluralFrench
