import Test262IntlUnboxBrand
import ObjectArrayDenseTrace
import ObjectArrayLiteralIterator

/-!
Use an incremental relation for the diagnostics and callbacks. Its input order comes from the dense literal iterator (BigInt) or the forEach visit trace (Number and String). Every attempted method preserves the history left by evaluation of the diagnostic argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnbox
open Values Objects


open ArrayCallback (Executes)
open ArrayCallback.Dense (buffer ops request events executes)
open Iteration.Indexed (start plain Collected)
open Intl.Options (ascii)

def invalidPrefix : Test → Text
  | .big => ascii "BigInt.prototype.toLocaleString did not throw with this = "
  | .text => ascii "String.prototype.localeCompare did not reject this = "
  | .number => ascii "Number.prototype.toLocaleString did not reject this = "

def message (t : Test) (x : Item) := invalidPrefix t ++ x.display t ++ [46]
def validFirst := ascii "Number.prototype.toLocaleString produces different results for Number value "
def validLast := ascii " and corresponding Number object."
def sameMessage (x : Item) := validFirst ++ x.display .number ++ validLast

def result (t : Test) : Trace :=
  match t with
  | .big => [.tag 1,.tag 3]
  | .number => [.value false]
  | .text => []

inductive Throws (t : Test) (prior : Symbols.Pool) :
    List Item → Trace → Trace → List Text → Prop where
  | done : Throws t prior [] h h []
  | step : Expected t x prior →
      Rejected t (x.value (issued prior).1) (scene (x.after t h)) →
      Throws t prior rest (x.after t h) u messages →
      Throws t prior (x::rest) h u (message t x::messages)

def check (t : Test) (x : Item) := admits t x && wrong t x

def effects (t : Test) (xs : List Item) (h : Trace) := xs.foldl (fun es x => x.after t es) h

theorem throws {t xs prior} (ok : xs.all (check t) = true) (initial : Symbols.Earlier prior)
    (h) : Throws t prior xs h (effects t xs h) (xs.map (message t)) := by
  induction xs generalizing h with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,check,Bool.and_eq_true] at ok
    exact .step (expected ok.1.1 initial) (rejected ok.1.2 _ _) (ih ok.2 _)

inductive Succeeds (prior : Symbols.Pool) (h : Trace) : List Item → List Text → Prop where
  | done : Succeeds prior h [] []
  | step : x.value (issued prior).1 = raw n → Same n → Expected .number x prior →
      x.after .number h = h → Succeeds prior h rest messages →
      Succeeds prior h (x::rest) (sameMessage x::messages)

theorem positive {prior} (initial : Symbols.Earlier prior) (h) :
    Succeeds prior h valid (valid.map sameMessage) :=
  .step (n:=.ofNat 5) rfl (same _) (expected rfl initial) rfl
    (.step (n:=.nan) rfl (same _) (expected rfl initial) rfl
      (.step (n:=decimal) rfl (same _) (expected rfl initial) rfl
        (.step (n:=.negInfinity) rfl (same _) (expected rfl initial) rfl .done)))

def values (sym : SymbolId) (xs : List Item) := xs.map (Item.value sym)
def literal (sym : SymbolId) (xs : List Item) : World :=
  ((scene []).allocate (buffer none (values sym xs))).2

def EachRow (sym : SymbolId) (xs : List Item) :=
  ∀ call fn, Executes (ops call fn (fun _ => true)) (literal sym xs) (request 6 fn)
    ⟨.normal .undef,literal sym xs,events 6 fn 0 (values sym xs)⟩

theorem each {xs : List Item} (ok : xs.length ≤ Arrays.maxLength) (sym) :
    EachRow sym xs := by
  have room : (values sym xs).length ≤ Arrays.maxLength := by
    rw [values,List.length_map];exact ok
  intro call fn
  apply executes call fn (proto:=none) rfl room
  generalize values sym xs = vs
  induction vs with
  | nil => rfl
  | cons x vs ih => exact ih

def ForOf (sym : SymbolId) (xs : List Item) :=
  ∀ layout, ∃ z, Collected (plain layout) (start (literal sym xs) 6 .value) (values sym xs) z ∧
    z.heap.node 6 = some (buffer none (values sym xs)) ∧ z.cursor.source = none

theorem iterated {xs : List Item} (ok : xs.length ≤ Arrays.maxLength) (sym) :
    ForOf sym xs := fun layout =>
  Iteration.Indexed.Literal.dense layout (by rfl) (by rw [values,List.length_map];exact ok)

def walked (t : Test) (sym : SymbolId) :=
  match t with
  | .big => ForOf sym (invalid t)
  | .number => EachRow sym (invalid t) ∧ EachRow sym valid
  | .text => EachRow sym (invalid t)

theorem walks (t sym) : walked t sym := by
  cases t with
  | big => exact iterated (by decide) sym
  | number => exact ⟨each (by decide) _,each (by decide) _⟩
  | text => exact each (by decide) _

structure Ran (t : Test) (prior : Symbols.Pool) : Prop where
  created : t = Test.big → Fresh prior
  visits : walked t (issued prior).1
  assertions : Throws t prior (invalid t) [] (result t) ((invalid t).map (message t))
  agree : t = Test.number → Succeeds prior (result t) valid (valid.map sameMessage)

theorem run (t : Test) {prior} (ok : Symbols.Earlier prior) : Ran t prior := by
  refine ⟨fun _ => fresh ok,walks ..,?_,fun _ => positive ok _⟩
  have good : (invalid t).all (check t) = true := by cases t <;> rfl
  have final : effects t (invalid t) [] = result t := by cases t <;> rfl
  rw [← final]
  exact throws good ok []

end JsProof.Test262.IntlUnbox
