import Test262IntlCaseRead
import Test262Source
import Test262Reflexivity

/-!
Script semantics under the finite TransformCase agreement assumption.
The realm lookup uses the unboxed literal as the property receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCase
open Values Objects


open Strings.SpecialCase (Language Engine Agrees HasMappings Transformed Direct)
open Strings.Casing (Direction)
open StringLocale (site initial)
open StringCalls (ops)
open Intl.Locales (text)

def acceptable (c : Trial) :=
  Strings.SpecialCase.verify c.locale c.direction c.input c.expected

def verify (p : Program) := !p.isEmpty && p.all acceptable

namespace Split
def done (p : Program) := p.all acceptable = true
theorem nil : done [] := rfl
theorem cons (c : Trial) (tail : Program)
    (head : acceptable c = true) (rest : done tail) : done (c::tail) :=
  (Bool.and_eq_true _ _).mpr ⟨head,rest⟩
theorem finish (p : Program) (nonempty : p.isEmpty = false) (all : done p) :
    verify p = true := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨nonempty,all⟩
end Split

theorem resolved (d : Direction) (s : Text) :
    StringMethodLoan.Resolved (site d) initial (text s) initial := by
  apply StringMethodLoan.resolved
  cases d <;> rfl

structure Answer (c : Trial) : Prop where
  listed : StringLocale.Listed c.direction
  lookup : StringMethodLoan.Resolved (site c.direction) initial (text c.input) initial
  canonical : Intl.Language.Necessary c.locale.tag ∧
    Intl.Canonical.normalized c.locale.tag = c.locale.tag
  direct : Direct c.locale c.direction c.input c.expected
  completion : ∀ (a : Language → Bool) (e : Engine), HasMappings a →
    Agrees e c.locale c.direction c.input →
    Strings.SpecialCase.apply a e c.locale c.direction ops initial (text c.input) =
      some (.ok c.expected,initial)

theorem answer {c} (ok : acceptable c = true) : Answer c := by
  have good := Strings.SpecialCase.verify_iff.mp ok
  exact ⟨StringLocale.listed _,resolved _ _,(Strings.SpecialCase.one _).2,good,
    fun _ _ supported consistent => good.runs consistent supported _ _⟩

def Passed (p : Program) := p.isEmpty = false ∧ ∀ c ∈ p, Answer c

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
  exact ⟨ok.1,fun c h => answer (ok.2 c h)⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlCase
