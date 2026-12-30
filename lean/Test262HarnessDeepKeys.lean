import Test262HarnessDeepBuild

/-!
For the accepted singleton UTF-16 property names, default Array sorting is unsigned code-unit order. Collect keys via ordinary for-in before sorting. This is independent of object creation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessDeep
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def units : List Text → Option (List Nat)
  | [] => some []
  | [k]::ks => do pure (k :: (← units ks))
  | _ => none

theorem units_exact {ks xs} (ok : units ks = some xs) :
    xs.map (fun k => [k]) = ks := by
  induction ks generalizing xs with
  | nil => cases ok;rfl
  | cons k ks ih =>
    cases k with
    | nil => cases ok
    | cons u us =>
      cases us with
      | cons => cases ok
      | nil =>
        obtain ⟨ys,more,last⟩ := Assign.bind_some_iff.mp ok
        cases last
        rw [List.map_cons,ih more]

def names (s : Store) (i : ObjectId) : Option (List Nat) := do
  let (ks,_) ← ForIn.run ForIn.still 32 s.heap (ForIn.start i)
  units ks

theorem enumerated {s i xs} (ok : names s i = some xs) :
    ∃ ks, xs.map (fun k => [k]) = ks ∧ ks.Nodup ∧ ∀ name, name ∈ ks ↔
      ∃ n owner d, Search s.heap i (.string name) n (some ⟨owner,d⟩) ∧ d.enumerable = true := by
  obtain ⟨⟨ks,t⟩,walk,last⟩ := Assign.bind_some_iff.mp ok
  exact ⟨ks,units_exact last,(ForIn.enumeration walk).2⟩

def place (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::place x ys

def sort : List Nat → List Nat
  | [] => []
  | x::xs => place x (sort xs)

theorem placed (x : Nat) (xs : List Nat) :
    List.Perm (place x xs) (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [place]
    by_cases le : x ≤ y
    · rw [ite_eq_left le]
    · rw [ite_eq_right le];exact .trans (.cons _ ih) (.swap _ _ _)

theorem permuted (xs : List Nat) : List.Perm (sort xs) xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (placed x (sort xs)).trans (.cons _ ih)

inductive Increasing : List Nat → Prop where
  | nil : Increasing []
  | one : Increasing [x]
  | more (le : x ≤ y) (tail : Increasing (y::ys)) : Increasing (x::y::ys)

theorem place_order (x : Nat) {xs} (ok : Increasing xs) : Increasing (place x xs) := by
  induction ok with
  | nil => exact .one
  | @one y =>
    rw [place]
    by_cases le : x ≤ y
    · rw [ite_eq_left le];exact .more le .one
    · rw [ite_eq_right le];exact .more (Nat.le_of_lt (Nat.lt_of_not_le le)) .one
  | @more y z zs yz rest ih =>
    rw [place]
    by_cases le : x ≤ y
    · rw [ite_eq_left le];exact .more le (.more yz rest)
    · rw [ite_eq_right le]
      rw [place] at ih ⊢
      by_cases xz : x ≤ z
      · rw [ite_eq_left xz] at ih ⊢
        exact .more (Nat.le_of_lt (Nat.lt_of_not_le le)) ih
      · rw [ite_eq_right xz] at ih ⊢
        exact .more yz ih

theorem sorted (xs : List Nat) : Increasing (sort xs) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact place_order x ih

end JsProof.Test262.HarnessDeep
