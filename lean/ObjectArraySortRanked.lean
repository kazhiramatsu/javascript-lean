import ObjectArraySortGrades
import ObjectArraySortDecorate

/-!
Give separate identities to occurrences, even when their payloads
are equal. Identity 0 is reserved for the dense container. The key
lookup indexes its immutable elements by identity. The output retains
those identities and the exact stable payload sequence.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySort.Ratings
open Values

variable {A : Type}

def lookup : List A → Nat → Option A
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => lookup xs n

def stamp (i : Nat) : List A → List (Nat × A)
  | [] => []
  | x::xs => (i,x)::stamp (i+1) xs

def address (p : Nat × A) : Value := .object (p.1+1)

def entry (grade : A → Grade) (p : Nat × A) : Entry :=
  ⟨(grade p.2).key,p.1,address p⟩

def gradeOf (grade : A → Grade) (xs : List A) : Keyer
  | .object (i+1) => (lookup xs i).map fun x => (grade x).key
  | _ => none

theorem unstamped (i : Nat) (xs : List A) : (stamp i xs).map Prod.snd = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [stamp,List.map_cons,ih]

theorem stamped {i : Nat} {x : Nat × A} {xs : List A} (hit : x ∈ stamp i xs) :
    ∃ j, x.1 = i+j ∧ lookup xs j = some x.2 := by
  induction xs generalizing i with
  | nil => cases hit
  | cons a xs ih =>
    rw [stamp] at hit
    rcases List.mem_cons.mp hit with eq | tail
    · subst x;exact ⟨0,rfl,rfl⟩
    · obtain ⟨j,index,atIndex⟩ := ih tail
      exact ⟨j+1,index.trans (Nat.succ_add _ _),atIndex⟩

theorem decorate_stamped (grade : A → Grade) (keyer : Keyer) {i : Nat} {xs : List A}
    (lookupOK : ∀ j x, lookup xs j = some x →
      keyer (.object ((i+j)+1)) = some (grade x).key) :
    decorate keyer i ((stamp i xs).map address) = some ((stamp i xs).map (entry grade)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have next : ∀ j y, lookup xs j = some y →
        keyer (.object ((i+1+j)+1)) = some (grade y).key := by
      intro j y hit
      rw [Nat.succ_add]
      exact lookupOK (j+1) _ hit
    rw [stamp,List.map_cons,List.map_cons,decorate]
    exact Assign.bind_some_iff.mpr ⟨_,lookupOK 0 x rfl,
      Assign.bind_some_iff.mpr ⟨_,ih next,rfl⟩⟩

def sortedRows (grade : A → Grade) (xs : List A) :=
  buckets (fun p => grade p.2) (stamp 0 xs)

theorem stable_payload (grade : A → Grade) (xs : List A) :
    (sortedRows grade xs).map Prod.snd = buckets grade xs := by
  rw [sortedRows,bucket_map,unstamped]

theorem sorted_values (grade : A → Grade) (rows : List (Nat × A)) :
    (rows.map (entry grade)).map Entry.value = rows.map address := by
  induction rows with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,List.map_cons,ih];rfl

theorem ranked (grade : A → Grade) (xs : List A) :
    Ordered (gradeOf grade xs) ((stamp 0 xs).map address) ((sortedRows grade xs).map address) := by
  have valid : ∀ j x, lookup xs j = some x →
      gradeOf grade xs (.object ((0+j)+1)) = some (grade x).key := by
    intro j x hit
    rw [Nat.zero_add,gradeOf,hit]
    rfl
  have start := decorate_stamped grade (gradeOf grade xs) valid
  have same : ∀ p, (entry grade p).key = (grade p.2).key := fun _ => rfl
  exact ⟨_,_,start,stable_buckets (fun p : Nat × A => grade p.2) (entry grade) same
    (decorated start).2.1,sorted_values grade (sortedRows grade xs)⟩

theorem unique_permutation (grade : A → Grade) (xs : List A) (ys : List Value)
    (stable : Ordered (gradeOf grade xs) ((stamp 0 xs).map address) ys) :
    ys = (sortedRows grade xs).map address :=
  stable.unique (ranked grade xs)

theorem identity_preserved {grade : A → Grade} {xs : List A} {p : Nat × A}
    (member : p ∈ sortedRows grade xs) : lookup xs p.1 = some p.2 := by
  have original : p ∈ stamp 0 xs := by
    rw [sortedRows,buckets] at member
    have fromGroup {k : Grade} {ys : List (Nat × A)}
        (ok : p ∈ group (fun u => grade u.2) k ys) : p ∈ ys := by
      induction ys with
      | nil => cases ok
      | cons x ys ih =>
        rw [group] at ok
        split at ok
        next =>
          rcases List.mem_cons.mp ok with rfl | rest
          · exact .head _
          · exact .tail _ (ih rest)
        next => exact .tail _ (ih ok)
    rcases List.mem_append.mp member with a | rest
    · exact fromGroup a
    rcases List.mem_append.mp rest with b | c
    · exact fromGroup b
    · exact fromGroup c
  obtain ⟨j,index,seen⟩ := stamped original
  rw [Nat.zero_add] at index
  rw [index,seen]

end JsProof.Objects.ArraySort.Ratings
