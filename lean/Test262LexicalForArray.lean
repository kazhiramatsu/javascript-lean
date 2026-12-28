import Test262LexicalForRun
import ObjectArrayEnds
import Test262ForOfArrayRealm

/-!
Each function reference has a lane and an allocation site. Index lookup uses ordinary [[Get]] on a projection of a pristine dense array. The push plan writes the new own data slot and length in that order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor


def pick {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i+1 => pick xs i

theorem present {α : Type} {xs : List α} {i v}
    (hit : pick xs i = some v) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    cases i with
    | zero => exact Nat.succ_pos _
    | succ i => exact Nat.succ_lt_succ (ih hit)

def identity (right : Bool) (f : Ref) := 2*f.id + if right then 9 else 8
def reference (right : Bool) (f : Ref) : Objects.Value := .object (identity right f)

theorem separate (f g : Ref) : identity false f ≠ identity true g := by
  change 2*f.id+8 ≠ 2*g.id+9
  by_cases h : f.id ≤ g.id
  · exact Nat.ne_of_lt (Nat.succ_le_succ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 8))
  · have h := Nat.lt_of_not_ge h
    have le := Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 8
    rw [Nat.mul_succ] at le
    exact Ne.symm (Nat.ne_of_lt le)

theorem local_eq {right f g} :
    identity right f = identity right g ↔ f.id = g.id := by
  unfold identity
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel h)
  · intro h
    rw [h]

def slots (right : Bool) (xs : List Ref) :=
  xs.map fun f => some (reference right f)

def array (right : Bool) (xs : List Ref) :=
  Objects.Arrays.build (some 1) xs.length (slots right xs)

theorem literal {xs : List Ref} (fit : xs.length ≤ Objects.Arrays.maxLength) (right : Bool) :
    ForOf.Sparse.Literal (slots right xs) (array right xs) := by
  have eq : (slots right xs).length = xs.length := List.length_map _
  have done := ForOf.Sparse.build (xs := slots right xs) (by rw [eq];exact fit)
  rw [eq] at done
  exact done

theorem slot {xs : List Ref} {i f}
    (hit : pick xs i = some f) (right : Bool) :
    Objects.Arrays.slot (slots right xs) i = some (reference right f) := by
  induction xs generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    cases i with
    | zero => cases hit; rfl
    | succ i => exact ih hit

theorem indexed {xs : List Ref} {i f}
    (fit : xs.length ≤ Objects.Arrays.maxLength) (hit : pick xs i = some f) (right : Bool) :
    ForOf.Sparse.Read (array right xs) i (.normal (reference right f),ForOf.Sparse.realm (array right xs)) :=
  ForOf.Sparse.slot_read (literal fit right) (Nat.lt_of_lt_of_le (present hit) fit) (slot hit right)

theorem inserted (right : Bool) (xs : List Ref) (f : Ref)
    (room : xs.length < Objects.Arrays.maxLength) :
    let n := xs.length
    let x := reference right f
    let h := ForOf.Sparse.realm (array right xs)
    let plan := Objects.ArrayEnds.insert 0 n n [x]
    Objects.ArrayEnds.add h 0 n n [x] = some (.normal plan,h) ∧
    plan.script = [.put 0 n x, .resize 0 (n+1)] ∧
    plan.answer = ForOf.Lexical.num (n+1) ∧
    ForOf.Sparse.Literal (slots right (xs ++ [f])) (array right (xs ++ [f])) ∧
    ForOf.Sparse.Read (array right (xs ++ [f])) n
      (.normal x,ForOf.Sparse.realm (array right (xs ++ [f]))) := by
  have fit : (xs ++ [f]).length ≤ Objects.Arrays.maxLength := by
    rw [List.length_append]; exact room
  have hit : pick (xs ++ [f]) xs.length = some f := by
    clear fit room
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  exact ⟨Objects.ArrayEnds.permitted (Nat.le_trans room (by decide :
    Objects.Arrays.maxLength ≤ Objects.ArraySearch.limit)),Objects.ArrayEnds.push _ _ _,
    rfl,literal fit right,indexed fit hit right⟩

end JsProof.Test262.LexicalFor
