import ObjectIntlDayPeriodPattern
import ObjectArrayJoinAligned

/-!
Dense text inputs for indexOf, the unused/unexpected filters,
and the Script's arrayAt helper. Absent values correspond to -1 for
indexOf and to undefined for arrayAt. Only a -1 lookbehind is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DayPeriod
open Values (Text)
open ArrayJoin (item)

def locate (x : Text) : List Text → Option Nat
  | [] => none
  | v::vs => if x = v then some 0 else (locate x vs).map Nat.succ

theorem found {x i xs} (h : locate x xs = some i) :
    item xs i = some x ∧ ∀ j, j < i → item xs j ≠ some x := by
  induction xs generalizing i with
  | nil => cases h
  | cons v vs ih =>
    rw [locate] at h
    split at h
    next eq =>
      cases h
      cases eq
      exact ⟨rfl,fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩
    next ne =>
      cases next : locate x vs with
      | none => rw [next] at h;cases h
      | some n =>
        rw [next] at h
        cases h
        obtain ⟨ok,earlier⟩ := ih next
        refine ⟨ok,?_⟩
        intro j lt
        cases j with
        | zero => exact fun bad => ne (Option.some.inj bad).symm
        | succ j => exact earlier j (Nat.lt_of_succ_lt_succ lt)

theorem seen {x : Text} {xs : List Text} (h : x ∈ xs) :
    ∃ i, locate x xs = some i := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    by_cases eq : x = y
    · exact ⟨0,by rw [locate,ite_eq_left eq]⟩
    · obtain ⟨i,yes⟩ := ih ((List.mem_cons.mp h).resolve_left eq)
      exact ⟨i+1,by rw [locate,ite_eq_right eq,yes];rfl⟩

def missing (haystack : List Text) : List Text → List Text
  | [] => []
  | x :: xs => if (locate x haystack).isNone then x::missing haystack xs
    else missing haystack xs

theorem noneMissing {input haystack} (valid : ∀ x ∈ input, x ∈ haystack) :
    missing haystack input = [] := by
  induction input with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,found⟩ := seen (valid _ (.head _))
    have rest := ih (fun y mem => valid y (.tail x mem))
    rw [missing]
    rw [found]
    exact rest

def arrayAt (xs : List Text) : Int → Option Text
  | .ofNat n => item xs n
  | .negSucc n => if n < xs.length then item xs (xs.length-(n+1)) else none

def before (xs : List Text) (i : Nat) := arrayAt xs (Int.ofNat i - 1)

theorem successor (xs : List Text) (i : Nat) : before xs (i+1) = item xs i := by
  change arrayAt xs (Int.ofNat i + 1 - 1) = _
  rw [Int.add_sub_cancel]
  rfl

theorem finalItem (xs : List Text) (x : Text) :
    item (xs ++ [x]) xs.length = some x := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem wraparound (xs : List Text) (x : Text) :
    before (xs ++ [x]) 0 = some x := by
  change (if 0 < (xs ++ [x]).length then item (xs ++ [x]) ((xs ++ [x]).length-1)
    else none) = _
  rw [List.length_append,List.length_singleton,ite_eq_left (Nat.succ_pos _),
    Nat.add_sub_cancel,finalItem]

theorem midnight (w r) : before (timeline w r) 0 = some night := by
  rw [timeline,block,block,block,block,block,List.append_nil,
    List.replicate_succ' (a:=night) (n:=r.dark)]
  repeat rw [← List.append_assoc]
  exact wraparound _ _

theorem recognized (w r) : missing (names w) (timeline w r) = [] ∧
    missing (timeline w r) (names w) = [] :=
  ⟨noneMissing (fun x => (contains w r x).mp),noneMissing (fun x => (contains w r x).mpr)⟩

end JsProof.Objects.Intl.DayPeriod
