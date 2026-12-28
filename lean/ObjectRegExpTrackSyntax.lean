import ObjectRegExpReferenceNames

/-! ECMA-262 (2025) §22.2.1.4 for the selected disjunctions,
sequences, nested captures and quantifiers. Duplicate labels in
different arms do not violate the separation check. Number captures
from the syntax tree, before matching, including the unchosen arms. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTracks
open Values (Text)
open RegExpNames (Names)
open RegExpReferenceNames (indices NamesAt)

inductive Term where
  | empty
  | literal (unit : Nat)
  | back (name : Text)
  | capture (name : Option Text) (p : Term)
  | seq (p q : Term)
  | alt (p q : Term)
  | times (n : Nat) (p : Term)
  deriving Lean.ToExpr, Repr

def Term.names : Term → Names
  | .empty | .literal _ | .back _ => []
  | .capture key p => key :: p.names
  | .seq p q | .alt p q => p.names ++ q.names
  | .times _ p => p.names

def apart (ys : Names) : Names → Bool
  | [] => true
  | none :: xs => apart ys xs
  | some name :: xs => decide (indices name 1 ys = []) && apart ys xs

def Apart (ys xs : Names) :=
  ∀ name, some name ∈ xs → ∀ i, ¬ NamesAt name 1 ys i

theorem absent_name :
    indices name n ns = [] ↔ ∀ i, ¬ NamesAt name n ns i := by
  constructor
  · intro empty i found
    have mem := RegExpReferenceNames.names_iff.mpr found
    rw [empty] at mem
    cases mem
  · intro no
    cases eq : indices name n ns with
    | nil => rfl
    | cons i rest =>
      have mem : i ∈ indices name n ns := by rw [eq];exact .head _
      exact False.elim (no i (RegExpReferenceNames.names_iff.mp mem))

theorem apart_iff : apart ys xs = true ↔ Apart ys xs := by
  induction xs with
  | nil =>
    constructor
    · intro _ name m;cases m
    · intro _;rfl
  | cons k xs ih =>
    cases k with
    | none =>
      rw [apart,ih]
      constructor
      · intro ok name m
        cases m with
        | tail _ m => exact ok name m
      · exact fun ok name m => ok name (.tail _ m)
    | some key =>
      rw [apart,Bool.and_eq_true_iff,decide_eq_true_iff,absent_name,ih]
      constructor
      · intro ok name m
        cases m with
        | head => exact ok.1
        | tail _ m => exact ok.2 name m
      · exact fun ok => ⟨ok key (.head _),fun name m => ok name (.tail _ m)⟩

def Term.checked (ns : Names) : Term → Bool
  | .empty | .literal _ => true
  | .back name => !decide (indices name 1 ns = [])
  | .capture key p => apart p.names [key] && p.checked ns
  | .seq p q => apart q.names p.names && p.checked ns && q.checked ns
  | .alt p q => p.checked ns && q.checked ns
  | .times _ p => p.checked ns

def Term.Legal (ns : Names) : Term → Prop
  | .empty | .literal _ => True
  | .back name => ∃ i, NamesAt name 1 ns i
  | .capture key p => Apart p.names [key] ∧ p.Legal ns
  | .seq p q => (Apart q.names p.names ∧ p.Legal ns) ∧ q.Legal ns
  | .alt p q => p.Legal ns ∧ q.Legal ns
  | .times _ p => p.Legal ns

theorem separated (p : Term) : p.checked ns = true ↔ p.Legal ns := by
  induction p with
  | empty | literal => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | back name =>
    rw [Term.checked,Term.Legal]
    constructor
    · intro yes
      cases eq : indices name 1 ns with
      | nil => rw [decide_eq_true eq] at yes;cases yes
      | cons i rest =>
        have mem : i ∈ indices name 1 ns := by rw [eq];exact .head _
        exact ⟨_,RegExpReferenceNames.names_iff.mp mem⟩
    · rintro ⟨i,found⟩
      rw [decide_eq_false (fun h => absent_name.mp h i found)];rfl
  | capture key p ih => rw [Term.checked,Term.Legal,Bool.and_eq_true_iff,apart_iff,ih]
  | seq p q hp hq =>
    rw [Term.checked,Term.Legal,Bool.and_eq_true_iff,Bool.and_eq_true_iff,apart_iff,hp,hq]
  | alt p q hp hq => rw [Term.checked,Term.Legal,Bool.and_eq_true_iff,hp,hq]
  | times n p ih => exact ih

end JsProof.Objects.RegExpTracks
