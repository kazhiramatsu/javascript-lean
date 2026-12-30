import Test262IntlCatalogEraRead
import ObjectIntlCatalogEraCompare

/-!
A proposal diagnostic. This is not a universal claim about
ECMA-402 implementations. The two answers come from distinct
permitted inputs to the same alias filter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogEra
open Values Objects


open Intl.Catalogue.Era

def verify (p : Program) := decide (p.entries = expected)

structure Passed (p : Program) : Prop where
  distinction : Distinct
  first : SortCopy p.entries
  checkOrder : Intl.Catalogue.Era.compare p.entries p.entries = true
  proposed : Intl.Catalogue.Era.compare (names table) p.entries = true
  observed : Intl.Catalogue.Era.compare (names extended) p.entries = false

theorem verified {p} (ok : verify p = true) : Passed p := by
  have same : p.entries = expected := of_decide_eq_true ok
  exact ⟨distinct,same.symm ▸ distinct.first,
    by rw [same]; exact distinct.firstPass,by rw [same]; exact distinct.proposalPass,
    by rw [same]; exact distinct.failed⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlCatalogEra
