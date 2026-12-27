import Test262AsyncPromise

/-!
ECMA-262 (2025) §27.2.4.1. After the finite input iterator is exhausted
the initial sentinel has been subtracted. The exact remaining count is
the number of empty cells. Callbacks write their own input position only,
including for arbitrary callback order and attempted duplicate calls.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values

abbrev Slots := List (Option Datum)

def vacant : Slots → Nat
  | [] => 0
  | v :: vs => vacant vs + (if v.isSome then 0 else 1)

def cell : Nat → Slots → Option (Option Datum)
  | _, [] => none
  | 0, x :: _ => some x
  | i+1, _ :: rest => cell i rest

def fill (v : Datum) : Nat → Slots → Option (Bool × Slots)
  | _, [] => none
  | 0, none :: rest => some (true,some v :: rest)
  | 0, some old :: rest => some (false,some old :: rest)
  | i+1, x :: rest => do
    let (fresh,tail) ← fill v i rest
    return (fresh,x :: tail)

theorem initially (n : Nat) : vacant (List.replicate n none) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,vacant,ih]
    rfl

theorem fill_open {i : Nat} {xs : Slots} (empty : cell i xs = some none) (x : Datum) :
    ∃ ys, fill x i xs = some (true,ys) ∧ cell i ys = some (some x) ∧
      vacant xs = vacant ys + 1 ∧ ys.length = xs.length := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => cases empty
    | cons y ys => cases y with
      | none => exact ⟨_,rfl,rfl,rfl,rfl⟩
      | some => cases empty
  | succ i ih =>
    cases xs with
    | nil => cases empty
    | cons y ys =>
      obtain ⟨after,put,there,count,len⟩ := ih empty
      refine ⟨y::after,?_,there,?_,?_⟩
      · rw [fill,put]; rfl
      · rw [vacant,vacant,count,Nat.add_right_comm]
      · rw [List.length_cons,List.length_cons,len]

theorem already_called {i : Nat} {xs : Slots} {x : Datum}
    (used : cell i xs = some (some x)) (other : Datum) : fill other i xs = some (false,xs) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => cases used
    | cons head tail => cases head with
      | none => cases used
      | some => rfl
  | succ i ih =>
    cases xs with
    | nil => cases used
    | cons head tail =>
      rw [fill,ih used]
      rfl

theorem fill_frame {i : Nat} {xs ys : Slots} {x : Datum} {fresh : Bool}
    (done : fill x i xs = some (fresh,ys)) (j : Nat) (other : j ≠ i) :
    cell j ys = cell j xs := by
  induction i generalizing xs ys j with
  | zero =>
    cases xs with
    | nil => cases done
    | cons head tail =>
      cases j with
      | zero => exact False.elim (other rfl)
      | succ j => cases head <;> cases done <;> rfl
  | succ i ih =>
    cases xs with
    | nil => cases done
    | cons head tail =>
      rw [fill] at done
      cases run : fill x i tail with
      | none => rw [run] at done; cases done
      | some pair =>
        obtain ⟨first,after⟩ := pair
        rw [run] at done
        cases done
        cases j with
        | zero => rfl
        | succ j => exact ih run j (fun eq => other (congrArg Nat.succ eq))

theorem fill_once {i : Nat} {xs ys : Slots} {x : Datum}
    (done : fill x i xs = some (true,ys)) :
    cell i xs = some none ∧ cell i ys = some (some x) ∧ vacant xs = vacant ys + 1 ∧
      ys.length = xs.length ∧ (∀ y, fill y i ys = some (false,ys)) := by
  have empty : cell i xs = some none := by
    induction i generalizing xs ys with
    | zero =>
      cases xs with
      | nil => cases done
      | cons head tail => cases head with
        | none => rfl
        | some => cases done
    | succ i ih =>
      cases xs with
      | nil => cases done
      | cons head tail =>
        rw [fill] at done
        cases run : fill x i tail with
        | none => rw [run] at done; cases done
        | some pair =>
          obtain ⟨first,after⟩ := pair
          rw [run] at done
          cases done
          exact ih run
  obtain ⟨after,wrote,hit,count,len⟩ := fill_open empty x
  rw [wrote] at done
  cases done
  exact ⟨empty,hit,count,len,already_called hit⟩

def matchesAll : Slots → List Datum → Bool
  | [], [] => true
  | some x :: xs, y :: ys => Harness.same x y && matchesAll xs ys
  | _, _ => false

theorem matchesAll_iff (xs : Slots) (ys : List Datum) :
    matchesAll xs ys = true ↔ xs = ys.map some := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp only [matchesAll,List.map_nil,List.cons_ne_nil,Bool.false_eq_true]
  | cons y ys ih =>
    cases xs with
    | nil => constructor <;> intro eq <;> cases eq
    | cons v vs =>
      cases v with
      | none => constructor <;> intro eq <;> cases eq
      | some x =>
        rw [matchesAll,Bool.and_eq_true,Harness.same_iff,ih,List.map_cons,
          List.cons.injEq,Option.some.injEq]

end JsProof.Test262.AsyncClassAll
