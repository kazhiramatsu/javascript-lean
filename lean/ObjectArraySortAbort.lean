import ObjectArraySort
import ObjectTypedSortAbort

/-!
ECMA-262 (2025) 23.1.3.30.1 and 23.1.3.30.2. The implementation
chooses an order of SortCompare queries over the collected values.
CompareArrayElements returns before calling the user comparator when
either operand is undefined. On the remaining projection use the
ordinary undefined receiver and the existing pair-and-count machine.
A threshold is a property of the schedule, independent of the sort
algorithm. No positive lower bound on comparisons is postulated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArraySort.Abort
open TypedArrays.Order (Query)
open TypedArrays.Order.Abort (Result issue run)

def calls (q : Query) := decide (q.1 ≠ .undef ∧ q.2 ≠ .undef)
def active (plan : List Query) := plan.filter calls

def Allowed (xs : List Value) (plan : List Query) :=
  ∀ q ∈ plan, q.1 ∈ xs ∧ q.2 ∈ xs

def Large (n : Nat) (xs : List Value) (plan : List Query) :=
  Allowed xs plan ∧ n ≤ (active plan).length

def trace (n : Nat) (plan : List Query) := run n 0 (active plan)

theorem short_left (y : Value) (qs : List Query) :
    active ((.undef,y)::qs) = active qs := by
  have no : calls (.undef,y) = false := decide_eq_false (fun h => h.1 rfl)
  rw [active,List.filter_cons,no];rfl

theorem short_right (x : Value) (qs : List Query) :
    active ((x,.undef)::qs) = active qs := by
  have no : calls (x,.undef) = false := decide_eq_false (fun h => h.2 rfl)
  rw [active,List.filter_cons,no];rfl

theorem valid {xs : List Value} {plan : List Query} (ok : Allowed xs plan) :
    ∀ q ∈ active plan, q.1 ∈ xs ∧ q.2 ∈ xs ∧ q.1 ≠ .undef ∧ q.2 ≠ .undef := by
  intro q inside
  obtain ⟨part,test⟩ := List.mem_filter.mp inside
  exact ⟨(ok _ part).1,(ok _ part).2,of_decide_eq_true test⟩

theorem threshold (n i : Nat) (qs : List Query) :
    (run (i+(n+1)) i qs).completion = .testError ↔ n+1 ≤ qs.length := by
  induction qs generalizing n i with
  | nil => exact ⟨(fun h => by cases h),fun h => False.elim (Nat.not_succ_le_zero n h)⟩
  | cons q qs ih =>
    rw [List.length_cons]
    cases n with
    | zero => exact ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _),fun _ => by rw [run,ite_eq_left rfl]⟩
    | succ n =>
      have ne : i+1 ≠ i+(n+1+1) := fun e =>
        Nat.noConfusion (Nat.succ.inj (Nat.add_left_cancel e))
      rw [run,ite_eq_right ne,Nat.succ_le_succ_iff]
      have eq : i+(n+1+1) = i+1+(n+1) := by rw [Nat.add_assoc i 1 (n+1),Nat.one_add]
      rw [eq]
      exact ih n (i+1)

theorem threshold_iff (n : Nat) (qs : List Query) :
    (trace (n+1) qs).completion = .testError ↔ n+1 ≤ (active qs).length := by
  have ok := threshold n 0 (active qs)
  rw [Nat.zero_add] at ok
  exact ok

theorem stop (n i : Nat) (qs : List Query) (enough : n+1 ≤ qs.length) :
    run (i+(n+1)) i qs = ⟨i+(n+1),(qs.take (n+1)).map issue,.testError⟩ := by
  induction qs generalizing n i with
  | nil => cases enough
  | cons q qs ih =>
    cases n with
    | zero => rw [run,ite_eq_left rfl];rfl
    | succ n =>
      have ne : i+1 ≠ i+(n+1+1) := fun e =>
        Nat.noConfusion (Nat.succ.inj (Nat.add_left_cancel e))
      have eq : i+(n+1+1) = i+1+(n+1) := by rw [Nat.add_assoc i 1 (n+1),Nat.one_add]
      rw [run,ite_eq_right ne,eq,ih n (i+1) (Nat.le_of_succ_le_succ enough)]
      rfl

theorem Large.stops {n : Nat} {xs : List Value} {plan : List Query}
    (ok : Large (n+1) xs plan) :
    trace (n+1) plan =
      ⟨n+1,((active plan).take (n+1)).map issue,.testError⟩ := by
  have yes := stop n 0 (active plan) ok.2
  rw [Nat.zero_add] at yes
  exact yes

theorem possible {xs : List Value} {x : Value} (inside : x ∈ xs) (defined : x ≠ .undef)
    (n : Nat) : ∃ qs, Large n xs qs := by
  induction n with
  | zero => exact ⟨[],(fun _ h => nomatch h),Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨qs,ok,room⟩ := ih
    refine ⟨(x,x)::qs,?_,?_⟩
    · intro q member
      cases member with
      | head => exact ⟨inside,inside⟩
      | tail _ p => exact ok _ p
    · have yes : calls (x,x) = true := decide_eq_true ⟨defined,defined⟩
      rw [active,List.filter_cons,yes,ite_eq_left rfl,List.length_cons]
      exact Nat.succ_le_succ room

end JsProof.Objects.ArraySort.Abort
