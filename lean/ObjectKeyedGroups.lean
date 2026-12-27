import ObjectKeyedKey

/-!
ECMA-262 2025 §7.3.34. Append values in encounter order, preserving
the first encounter order of keys. Each successful update retains
nonempty, unique, admissible groups.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Groups
inductive Mode where
  | collection
  | property
  deriving Repr, Lean.ToExpr, DecidableEq

structure Group where
  key : Value
  members : List Value
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Rows := List Group

def asValue : Key → Value
  | .symbol i => .symbol i
  | .string s => .primitive (.text s)

def Allowed : Mode → Value → Prop
  | .collection,k => canonical k = k
  | .property,k => ∃ p, asValue p = k

def lookup (k : Value) : Rows → Option (List Value)
  | [] => none
  | g::gs => if g.key = k then some g.members else lookup k gs

def add (k v : Value) : Rows → Rows
  | [] => [⟨k,[v]⟩]
  | g::gs => if g.key = k then ⟨g.key,g.members ++ [v]⟩::gs else g::add k v gs

def count : Rows → Nat
  | [] => 0
  | g::gs => g.members.length + count gs

def Valid (mode : Mode) : Rows → Prop
  | [] => True
  | g::gs => Allowed mode g.key ∧ g.members ≠ [] ∧ lookup g.key gs = none ∧ Valid mode gs

variable {k j v : Value} {gs : Rows} {mode : Mode} {vs : List Value}

theorem collection (v : Value) : Allowed .collection (canonical v) := canonical_idempotent _

theorem property (k : Key) : Allowed .property (asValue k) := ⟨_,rfl⟩

theorem lookup_add (k v : Value) (gs : Rows) :
    lookup k (add k v gs) = some ((lookup k gs).getD [] ++ [v]) := by
  induction gs with
  | nil => rw [add,lookup,lookup,ite_eq_left rfl];rfl
  | cons g gs ih =>
    rw [add]
    by_cases eq : g.key = k
    · rw [ite_eq_left eq,lookup,ite_eq_left eq,lookup,ite_eq_left eq]
      rfl
    · rw [ite_eq_right eq,lookup,ite_eq_right eq,lookup,ite_eq_right eq,ih]

theorem lookup_other (diff : j ≠ k) (v : Value) (gs : Rows) :
    lookup j (add k v gs) = lookup j gs := by
  induction gs with
  | nil => rw [add,lookup,lookup,ite_eq_right (Ne.symm diff)];rfl
  | cons g gs ih =>
    rw [add]
    by_cases eq : g.key = k
    · have no : g.key ≠ j := fun hit => diff (hit.symm.trans eq)
      rw [ite_eq_left eq,lookup,ite_eq_right no,lookup,ite_eq_right no]
    · rw [ite_eq_right eq,lookup,lookup,ih]

theorem count_add (k v : Value) (gs : Rows) : count (add k v gs) = count gs + 1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [add]
    by_cases eq : g.key = k
    · rw [ite_eq_left eq,count,count]
      dsimp only
      rw [List.length_append,Nat.add_right_comm]
      rfl
    · rw [ite_eq_right eq,count,count,ih,Nat.add_assoc]

theorem first_seen (absent : lookup k gs = none) (v : Value) :
    add k v gs = gs ++ [⟨k,[v]⟩] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [lookup] at absent
    by_cases eq : g.key = k
    · rw [ite_eq_left eq] at absent;cases absent
    · rw [ite_eq_right eq] at absent
      rw [add,ite_eq_right eq,ih absent];rfl

theorem repeat_key (found : lookup k gs = some vs) (v : Value) :
    (add k v gs).map Group.key = gs.map Group.key := by
  induction gs with
  | nil => cases found
  | cons g gs ih =>
    rw [add]
    by_cases eq : g.key = k
    · rw [ite_eq_left eq]
      rfl
    · rw [lookup,ite_eq_right eq] at found
      rw [ite_eq_right eq,List.map_cons,List.map_cons,ih found]

theorem Valid.added (valid : Valid mode gs) (key : Allowed mode k) (v : Value) :
    Valid mode (add k v gs) := by
  induction gs with
  | nil => exact ⟨key,(fun bad => by cases bad),rfl,True.intro⟩
  | cons g gs ih =>
    rw [add]
    by_cases eq : g.key = k
    · rw [ite_eq_left eq]
      refine ⟨valid.1,?_,valid.2.2⟩
      intro bad
      have len := congrArg List.length bad
      rw [List.length_append] at len
      cases len
    · rw [ite_eq_right eq]
      exact ⟨valid.1,valid.2.1,(lookup_other eq _ _).trans valid.2.2.1,ih valid.2.2.2⟩

end Groups

end JsProof.Objects.Keyed
