import Test262JSONStringify
import Test262JSONDecimal

/-! Finite tables of pure decimal expressions. Every assertion rebuilds
its own data-only literal. No object identity, function or accessor can
escape into the next comparison. The numeric result is the only binding
used by the serializer. The second column is read by the checks only. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringNumber
open Values (Text Number)
open JSONStringRealm (State initial)
open JSONStringValue (Term)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Row where
  input : JSONDecimal.Expr
  expected : Text
  deriving Repr, Lean.ToExpr

abbrev Format := List (Option Text)

def fill (slot : Text) : Format → Text
  | [] => []
  | x::xs => x.getD slot ++ fill slot xs

structure Assertion where
  term : Term
  expectation : Format
  diagnostic : Format
  deriving Repr, Lean.ToExpr

structure Loop where
  value : String
  assertions : List Assertion
  deriving Repr, Lean.ToExpr

structure Program where
  rows : List Row
  loop : Loop
  deriving Repr, Lean.ToExpr

def frame (v : String) (n : Number) : State :=
  { initial with extra := { locals := [(v,.primitive (.number n))] } }

def want (s : Text) (q : Assertion) := some (fill s q.expectation)

def compare (state : State) (s : Text) (q : Assertion) : Bool :=
  decide ((fill s q.expectation).length ≤ 9007199254740991) &&
  decide ((fill s q.diagnostic).length ≤ 9007199254740991) &&
  (JSONStringify.observe state {value := q.term} (.same (want s q))).isSome

def Compares (state : State) (s : Text) (q : Assertion) :=
  (fill s q.expectation).length ≤ 9007199254740991 ∧
  (fill s q.diagnostic).length ≤ 9007199254740991 ∧
  ∃ h, JSONStringify.Called state {value := q.term} (.normal (want s q),h)

theorem compared {state s q} (ok : compare state s q = true) : Compares state s q := by
  rw [compare,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1.1,of_decide_eq_true ok.1.2,?_⟩
  have someReply := ok.2
  cases h : JSONStringify.observe state {value := q.term} (.same (want s q)) with
  | none => rw [h] at someReply; cases someReply
  | some t =>
    cases JSONStringify.observed h with
    | text call => exact ⟨t,call⟩

def run (body : Loop) (r : Row) : Option Unit := do
  let n ← JSONDecimal.compute r.input
  guard n.isFinite
  let text ← NumberText.render n
  guard (decide (text = r.expected))
  guard (body.assertions.all (compare (frame body.value n) r.expected))
  return ()

def Passes (body : Loop) (r : Row) :=
  ∃ n, JSONDecimal.Computes r.input n ∧ n.isFinite = true ∧
    NumberText.spelling n = r.expected ∧ NumericText.toNumber r.expected = some (NumberText.canonical n) ∧
    ∀ q ∈ body.assertions, Compares (frame body.value n) r.expected q

theorem passed {body r} (ok : (run body r).isSome = true) : Passes body r := by
  cases h : run body r with
  | none => rw [h] at ok; cases ok
  | some u =>
    unfold run at h
    obtain ⟨n,eval,h⟩ := bind_some_iff.mp h
    obtain ⟨_,finite,h⟩ := bind_some_iff.mp h
    obtain ⟨text,render,h⟩ := bind_some_iff.mp h
    obtain ⟨_,matchText,h⟩ := bind_some_iff.mp h
    obtain ⟨_,claims,_⟩ := bind_some_iff.mp h
    have eq := of_decide_eq_true (acceptedGuard matchText)
    rw [eq] at render
    obtain ⟨spelling,roundtrip⟩ := NumberText.render_iff.mp render
    refine ⟨n,JSONDecimal.compute_iff.mp eval,acceptedGuard finite,spelling,roundtrip,?_⟩
    exact fun q member => compared ((Values.checked_all ..).mp (acceptedGuard claims) q member)

def checkRows (l : Loop) (rows : List Row) := rows.all (fun r => (run l r).isSome)
def check (p : Program) := checkRows p.loop p.rows
def Verified (p : Program) := ∀ row ∈ p.rows, Passes p.loop row

theorem verified {p} (ok : check p = true) : Verified p :=
  fun _ member => passed ((Values.checked_all ..).mp ok _ member)

theorem splitRows {l : Loop} (n : Nat) (rows : List Row)
    (left : checkRows l (rows.take n) = true)
    (right : checkRows l (rows.drop n) = true) : checkRows l rows = true := by
  induction n generalizing rows with
  | zero => exact right
  | succ n ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      rw [List.take_succ_cons,checkRows,List.all_cons,Bool.and_eq_true] at left
      rw [checkRows,List.all_cons,Bool.and_eq_true]
      exact ⟨left.1,ih rs left.2 right⟩

end JsProof.Test262.JSONStringNumber
