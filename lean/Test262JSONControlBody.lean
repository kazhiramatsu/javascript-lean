import ObjectArrayForInWalk
import Test262JSONDirectCall

/-! Reuse the ParseJSON negative proof for a callback over an array
cell. All additions are concatenations of primitive strings. The var
initializer is abruptly completed before its assignment can run. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONControlLoop
open Values Objects

inductive Piece where
  | literal (units : Text)
  | item
  deriving Repr, Lean.ToExpr

structure Program where
  inputs : List Text
  pieces : List Piece
  deriving Repr, Lean.ToExpr

def assemble (s : Text) : List Piece → Text
  | [] => []
  | .literal x :: tail => x ++ assemble s tail
  | .item :: tail => s ++ assemble s tail

def included : Piece → Bool
  | .item => true
  | _ => false

def configured (p : Program) :=
  !p.inputs.isEmpty && decide (p.inputs.length ≤ Arrays.maxLength) && p.pieces.any included

def rejected (parts : List Piece) (x : Text) : Bool :=
  let text := assemble x parts
  decide (text.length ≤ 9007199254740991) && (JSONGrammar.valid text).any (!·)

def Rejected (parts : List Piece) (x : Text) : Prop :=
  let text := assemble x parts
  text.length ≤ 9007199254740991 ∧ ¬ JSONGrammar.Valid text ∧
    JSONDirect.Called none (.scalar (.plain (.text text))) .syntaxError

theorem raises {parts x} (ok : rejected parts x = true) : Rejected parts x := by
  obtain ⟨bound,bad⟩ := Bool.and_eq_true_iff.mp ok
  have invalid : JSONGrammar.valid (assemble x parts) = some false := by
    cases read : JSONGrammar.valid (assemble x parts) with
    | none => rw [read] at bad; cases bad
    | some b =>
      cases b with
      | true => rw [read] at bad; cases bad
      | false => rfl
  have no := JSONGrammar.syntax_error invalid
  exact ⟨of_decide_eq_true bound,no,.scalar rfl .text (.invalid no)⟩

def safe (parts : List Piece) (v : Objects.Value) :=
  ∃ input, v = .primitive (.text input) ∧ Rejected parts input

def cells (xs : List Text) := xs.map (fun x => Objects.Value.primitive (.text x))

theorem all_cells {parts xs} (ok : List.all xs (rejected parts) = true) :
    ∀ v ∈ cells xs, safe parts v := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro v member
    cases member with
    | head => exact ⟨x,rfl,raises one⟩
    | tail _ h => exact ih rest _ h

def check (p : Program) := configured p && p.inputs.all (rejected p.pieces)

def Verified (p : Program) : Prop :=
  configured p = true ∧
  (∀ s ∈ p.inputs, Rejected p.pieces s) ∧
  Arrays.DenseForIn.Executed (safe p.pieces) (cells p.inputs)

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨fit,all⟩ := Bool.and_eq_true_iff.mp ok
  have count := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fit).1).2
  have small : (cells p.inputs).length ≤ Arrays.maxLength := by
    rw [cells,List.length_map]
    exact of_decide_eq_true count
  exact ⟨fit,fun s mem => raises ((checked_all _ _).mp all _ mem),
    Arrays.DenseForIn.enumerated small (all_cells all)⟩

end JsProof.Test262.JSONControlLoop
