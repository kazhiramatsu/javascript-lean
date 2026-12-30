import Test262IntlSignRead
import Test262IntlSignRun

/-!
Both Script variants use format as a repeatedly acquired bound function.
Pass names the finite locale profile explicitly. A different set of
patterns or a different locale fallback is outside this certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSign
open Values Objects


open Intl.Sign
open Intl.Bound (State)

def Returned (d : Data) (s : Style) (m : Display) (x : Operand) (y : Text) :=
  (∀ (h : State) proto fn legacy fallback,
    let (i,start) := Intl.Bound.create .number proto h
    ∃ k t, Intl.Bound.getter .number fn legacy fallback (.object i) start =
        (.normal (.object k),t) ∧
      start.node k = none ∧ t.extra.captures k = some (.number,i) ∧
      ∀ mode other, Intl.Bound.getter .number fn mode other (.object i) t =
        (.normal (.object k),t)) ∧
    (partition d s m x).flatMap Prod.snd = y

def verify (p : Program) :=
  decide (outputs Intl.Sign.format (profile p.site) p.form = p.expected)

structure Passed (p : Program) : Prop where
  order : Rows (Returned (profile p.site) p.form.style) p.form p.form.modes p.expected
  constructions : p.expected.length = p.form.modes.length
  assertions : p.expected.flatten.length = p.form.count

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  have all : Rows (Returned (profile p.site) p.form.style) p.form p.form.modes p.expected := by
    rw [← ok]
    exact complete (fun _ _ => ⟨captured,rfl⟩)
  exact ⟨all,all.length.1,all.length.2⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlSign
