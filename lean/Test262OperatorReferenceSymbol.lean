import Test262OperatorReferenceRead
import ObjectToDescriptor
import Test262SymbolJournal

/-!
For every prior symbol registry and allocation history, Symbol()
receives a new local identity with no description. The branch proof
does not depend on the identity chosen by the engine. A bare Symbol
must not be SameValue to true despite successful ToBoolean.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorReference
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Values (Text)

open JsProof.Objects (SymbolId)
open Symbols (Pool Journal Earlier replay next)
abbrev V := Objects.Value

def Term.eval (v : V) : Term → V
  | .ref => v
  | .negate => .primitive (.flag (!Objects.Properties.truthy v))
  | .twice =>
    let neg := Objects.Value.primitive (.flag (!Objects.Properties.truthy v))
    .primitive (.flag (!Objects.Properties.truthy neg))

def Term.holds (v : V) (t : Term) : Bool := Objects.Properties.truthy (t.eval v)

def Check.matchesValue (v : V) (c : Check) : Bool :=
  decide (c.term.eval v = .primitive (.flag c.expected))

inductive Exit where
  | failed (index : Nat) (message : Text)
  | explicitThrow (message : Text)
  | passed
  deriving DecidableEq, Repr

def run (b : Branch) (v : V) : Exit :=
  if !b.first.matchesValue v then .failed 1 b.first.message
  else if !b.second.matchesValue v then .failed 2 b.second.message
  else if b.guard1.holds v then .explicitThrow b.fail1
  else if b.guard2.holds v then
    if b.expected then .passed else .failed 3 b.message
  else .explicitThrow b.fail2

def Conditions (b : Branch) (v : V) :=
  b.first.matchesValue v = true ∧ b.second.matchesValue v = true ∧
  b.guard1.holds v = false ∧ b.guard2.holds v = true ∧ b.expected = true

theorem run_iff {b v} : run b v = .passed ↔ Conditions b v := by
  unfold run Conditions
  cases b.first.matchesValue v <;> cases b.second.matchesValue v <;>
    cases b.guard1.holds v <;> cases b.guard2.holds v <;> cases b.expected <;>
    first | exact ⟨fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩
          | constructor
            · intro k; cases k
            · rintro ⟨a,b,c,d,e⟩
              first | cases a; done | cases b; done | cases c; done | cases d; done | cases e; done

theorem symbol_truth (id : SymbolId) :
    Objects.Properties.truthy (.symbol id) = true ∧
    Term.negate.eval (.symbol id) = .primitive (.flag false) ∧
    Term.twice.eval (.symbol id) = .primitive (.flag true) :=
  ⟨rfl,rfl,rfl⟩

theorem same_assertion (c : Check) (i j : SymbolId) :
    c.matchesValue (.symbol i) = c.matchesValue (.symbol j) := by
  obtain ⟨t,b,_⟩ := c
  cases t <;> cases b <;> rfl

theorem same_test (c : Term) (i j : SymbolId) :
    c.holds (.symbol i) = c.holds (.symbol j) := by cases c <;> rfl

theorem independent (b : Branch) (i j : SymbolId) :
    run b (.symbol i) = run b (.symbol j) := by
  unfold run
  rw [same_assertion _ i j,same_assertion _ i j,same_test _ i j,same_test _ i j]

def Conforms (b : Branch) : Prop :=
  ∀ (prior : Pool) (history : Journal), Earlier prior →
    let fresh := next (replay prior history)
    Symbols.find (.localId history.length none) (replay prior (.create none::history)) =
      some fresh ∧
    (∀ x i, Symbols.find x (replay prior history) = some i → i ≠ fresh) ∧
    Conditions b (.symbol fresh)

theorem conforms_iff {b} : run b (.symbol 0) = .passed ↔ Conforms b := by
  constructor
  · intro ok prior history valid
    have alloc := Symbols.creates_fresh valid history none
    exact ⟨alloc.1,alloc.2,run_iff.mp ((independent b _ 0).trans ok)⟩
  · intro correct
    have ok := correct [] [] Symbols.empty_earlier
    exact (independent b 0 _).trans (run_iff.mpr ok.2.2)

end JsProof.Test262.OperatorReference
