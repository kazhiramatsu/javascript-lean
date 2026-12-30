import Test262IntlCollatorPunctRead
import Test262Reflexivity
import Test262Source

/-!
An explicit option needs no locale defaults. The default assertions use
the three named Booleans, whereas the numeric comparison assertions only
depend on the ordering weights and numerical convention, not on defaults.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorPunct
open Values Objects


open Intl.CollatorPunct

def fallbackAt : Defaults
  | .english | .japanese => false
  | .thai => true

def verify : Mode → Program → Bool
  | .explicit,.explicit | .compare,.compare => true
  | .defaults,.defaults xs => decide (xs = languages.map fallbackAt)
  | _,_ => false

def ObservedDefaults (d : Defaults) (xs : List Bool) :=
  xs = languages.map d ∧ ∀ l, Missing d l (fallbackAt l)

theorem accepted {d : Defaults} {xs} (ok : xs = languages.map fallbackAt)
    (matchesData : ∀ l, d l = fallbackAt l) : ObservedDefaults d xs := by
  constructor
  · rw [ok]
    change [fallbackAt .english,fallbackAt .thai,fallbackAt .japanese] =
      [d .english,d .thai,d .japanese]
    rw [matchesData,matchesData,matchesData]
  · intro l
    rw [← matchesData l]
    exact missing d l

theorem necessary {d xs} (seen : ObservedDefaults d xs) :
    ∀ l, d l = fallbackAt l := fun l => required (seen.2 l)

def Passed : Mode → Program → Prop
  | .explicit,.explicit => ∀ d l b, Explicit d l b
  | .defaults,.defaults xs => ∀ d : Defaults,
    (∀ l, d l = fallbackAt l) → ObservedDefaults d xs
  | .compare,.compare => Intl.CollatorSort.Cached ∧
    ∀ d : Data, Convention d → ∀ l b, Checked d l b
  | _,_ => False

theorem verified {profile p} (done : verify profile p = true) : Passed profile p := by
  cases profile <;> cases p <;> try contradiction
  · exact Intl.CollatorPunct.explicit
  · rw [verify,decide_eq_true_eq] at done
    exact fun _ => accepted done
  · exact ⟨Intl.CollatorSort.cached,fun _ data => checked data⟩


def Pass (profile : Mode) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed profile p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {profile : Mode}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify profile p = true) (mode : Bool) : Pass profile mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlCollatorPunct
