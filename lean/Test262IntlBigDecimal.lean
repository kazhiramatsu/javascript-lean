import Test262IntlBigDecimalRead
import ObjectIntlBigDecimalCall
import Test262Source
import Test262Reflexivity

/-!
The script succeeds only after all rows have run in order through the
intrinsic BigInt method, including the last row outside safe integers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlBigDecimal
open Values Objects


open Intl.BigDecimal (Site Called render called)

def acceptable (l : Site) (t : Entry) := decide (render l.data t.settings t.value = some t.expected)
def verify (p : Program) := !p.tests.isEmpty && p.tests.all (acceptable p.locale)

inductive Steps (l : Site) : List Entry → Nat → Prop where
  | done : Steps l [] 0
  | next (t : Entry) : Called l t.settings t.value t.expected → Steps l ts n →
      Steps l (t::ts) (n+1)

theorem every {l : Site} {xs} (ok : List.all xs (acceptable l) = true) :
    Steps l xs xs.length := by
  induction xs with
  | nil => exact .done
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true,acceptable,decide_eq_true_eq] at ok
    exact .next t (called ok.1) (ih ok.2)

def Passed (p : Program) := p.tests.isEmpty = false ∧ Steps p.locale p.tests p.tests.length

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1,every ok.2⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlBigDecimal
