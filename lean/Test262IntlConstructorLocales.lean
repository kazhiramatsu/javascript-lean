import Test262IntlConstructorLocalesRead

/-!
The source supplies the expected locale in each row. Bind the row
sequence and both error cases to the Script. The ambient default remains
arbitrary and all host matching assumptions are explicit in Matches.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConstructorLocales
open Values Objects


open Intl.ConstructorLocales
open Intl.Filter (noArguments)

def count (f : Family) := if f = .segmenter then 12 else 7
def verify (p : Program) :=
  decide (p.rows.length = count p.family) && p.rows.all (Row.valid p.family)

inductive Executed (f : Family) (d : Data) : List Row → Prop where
  | nil : Executed f d []
  | cons {row : Row} : row.Holds f d → Executed f d rows → Executed f d (row :: rows)

theorem run {f : Family} {d : Data} {rows : List Row} (data : Matches f d)
    (ok : rows.all (Row.valid f) = true) : Executed f d rows := by
  induction rows with
  | nil => exact .nil
  | cons row rows ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .cons (normal data ok.1) (ih ok.2)

structure Passed (p : Program) : Prop where
  complete : p.rows.length = count p.family
  satisfiable : ∀ home, ∃ d : Data, d.home = home ∧ Matches p.family d
  successes : ∀ d, Matches p.family d →
    Matcher .absent noArguments ∧ answer d .absent [] = d.home ∧
    Resolved p.family d.home ∧ Executed p.family d p.rows
  each : p.family = .duration → Iterate p.family
  failures : p.family ≠ .duration → Bad.oed.Rejected p.family ∧ Bad.privateUse.Rejected p.family

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,fun home => ⟨⟨home,fun _ => first p.family⟩,rfl,consistent _ home⟩,?_,fun _ => iterate _,
    fun _ => ⟨abrupt ..,abrupt ..⟩⟩
  intro d data
  obtain ⟨a,b,c⟩ := defaulted data
  exact ⟨a,b,c,run data ok.2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlConstructorLocales
