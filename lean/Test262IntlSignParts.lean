import Test262IntlSignPartsObserved
import Test262IntlSignPartsRead
import Test262IntlSignRun

/-!
Connect both Script variants to the construction and comparison traces.
Every expected pair has to agree with a fresh actual result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSignParts
open Values Objects


open Intl.Sign (partition profile)
open IntlSign (Rows outputs complete)

def verify (p : Program) :=
  decide (outputs partition (profile p.site) p.form = p.expected)

structure Passed (p : Program) : Prop where
  order : Rows (Observed p.form.table (profile p.site) p.form.style)
    p.form p.form.modes p.expected
  constructions : p.expected.length = p.form.modes.length
  calls : p.expected.flatten.length = p.form.count

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  have all : Rows (Observed p.form.table (profile p.site) p.form.style)
      p.form p.form.modes p.expected := by
    rw [← ok]
    exact complete (observed p.form.table (profile p.site) p.form.style)
  exact ⟨all,all.length.1,all.length.2⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlSignParts
