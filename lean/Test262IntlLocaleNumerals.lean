import Test262IntlLocaleNumeralsRead
import Test262Source
import Test262Reflexivity

/-!
Keep published and draft outcomes in each Script mode and expose the actual
diagnostic text by zero-based ordinal. The two assumptions are availability
of matched NumberFormat data and the distinct file-specific LocaleData.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleNumerals
open Values Objects


open Intl.LocaleNumerals
open IntlLocaleDirection (Observed)

def verify (p : Program) :=
  (study.all fun l => l.tag.accepted) && decide (p.labels.length = 6)

def Realized (xs : List Text) := ∀ (S : Type) (f : Arrays.Factory S) (h : Heap S),
  ∃ i t, Enumerate.create f h (values xs) = some (i,t) ∧
    Enumerate.Created f h (values xs) i t

structure Passed (p : Program) : Prop where
  count : p.labels.length = 6
  possible : ∀ l, LocaleData (exampleEntry l) l
  initialized : ∀ l ∈ study, ∀ (S : Type) r (h : Heap S), Intl.LocaleDirection.Prepared l.tag r h
  arrays : ∀ l d, LocaleData d l → Realized d.draft ∧ Realized d.current
  outcomes : ∀ d, (∀ l, LocaleData (d l) l) →
    Observed (results d Catalog.draft) none ∧ Observed (results d Catalog.current) (some 2)

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,checked_all,decide_eq_true_eq] at ok
  exact ⟨ok.2,attainable,fun l hit _ _ _ => Intl.LocaleDirection.prepared (ok.1 l hit) _ _,
    fun _ d valid => ⟨fun _ _ _ => dense valid.fits _ _,
      fun _ _ _ => dense (xs:=d.current) (show 1 ≤ Arrays.maxLength from by decide) _ _⟩,
    fun _ => comparison⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlLocaleNumerals
