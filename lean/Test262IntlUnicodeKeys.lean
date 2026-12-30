import Test262IntlUnicodeKeysRead

/-!
Independent proofs of complete enumeration and per-observation results.
The generator is exhausted only after both loops finish normally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnicodeKeys
open Values Objects


open Intl.UnicodeKeys
open Intl.Options (ascii)

def verify (p : Program) : Bool :=
  decide (p.tests = match p.form with | .truth => [] | .yes => aliases)

structure Passed (p : Program) : Prop where
  constants : alphabet = ascii "abcdefghijklmnopqrstuvwxyz" ∧ digits = ascii "0123456789"
  execution : Sequence 0 936
  iterations : ∀ n, n < 936 →
    Step (before n) (some (key n)) (before (n+1)) ∧
    Call p.form (key n) (expected p.tests p.form (key n))
  exhausted : Step (before 936) none .done ∧ Step .done none .done
  noEarlyExit : ∀ n, n < 936 → ∀ s, ¬ Step (before n) none s
  exhaustive : ∀ a b, ukey a b →
    ∃ n, n < 936 ∧ key n = [a,b] ∧ ∀ m, m < 936 → key m = [a,b] → m = n

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  have table : p.form = .yes → p.tests = aliases := by
    intro yes
    have eq := of_decide_eq_true ok
    rw [yes] at eq
    exact eq
  exact ⟨spelling,sequence rfl,fun n lt => ⟨yielded lt,call p.form lt table⟩,
    ⟨finished,closed⟩,fun _ lt => premature lt,fun _ _ good => covers good⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlUnicodeKeys
