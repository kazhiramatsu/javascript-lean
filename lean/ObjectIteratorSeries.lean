import ObjectIteratorControl

/-!
Shared direct and delegated access to finite generators without a
finally block. A normal next consumes one yield. Return discards the
whole remaining continuation. The projection to remaining values merges
the completed and suspended-after-last-yield states only when no future
request in this fragment can distinguish them.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Series
open Helper (Request)

variable {α : Type}

def ask : List α → Request → Option α × List α
  | _,.leave => (none,[])
  | [],.next => (none,[])
  | x::xs,.next => (some x,xs)

def run (xs : List α) : List Request → List (Option α) × List α
  | [] => ([],xs)
  | q::qs =>
    let (v,rest) := ask xs q
    let (vs,last) := run rest qs
    (v::vs,last)

def demand : List Request → Nat
  | [] | .leave::_ => 0
  | .next::qs => demand qs + 1

theorem appended (xs : List α) (qs more : List Request) :
    run xs (qs ++ more) =
    ((run xs qs).1 ++ (run (run xs qs).2 more).1,(run (run xs qs).2 more).2) := by
  induction qs generalizing xs with
  | nil => rfl
  | cons q qs ih =>
    exact congrArg (fun r : List (Option α) × List α => ((ask xs q).1::r.1,r.2))
      (ih (ask xs q).2)

theorem empty (qs : List Request) :
    run ([] : List α) qs = (List.replicate qs.length none,[]) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q <;> rw [run,List.length_cons,List.replicate_succ] <;>
      exact congrArg (fun r : List (Option α) × List α => (none::r.1,r.2)) ih

theorem stopped (xs : List α) (qs : List Request) :
    run xs (.leave::qs) = (List.replicate (qs.length+1) none,[]) := by
  rw [run,List.replicate_succ]
  exact congrArg (fun r : List (Option α) × List α => (none::r.1,r.2)) (empty qs)

theorem outputs (xs : List α) (qs : List Request) :
    (run xs qs).1 =
      (xs.take (demand qs)).map some ++
        List.replicate (qs.length - (xs.take (demand qs)).length) none := by
  induction qs generalizing xs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | leave => rw [stopped];rfl
    | next =>
      cases xs with
      | nil => rw [empty];rfl
      | cons x xs =>
        rw [run,demand,List.take_succ_cons,List.map_cons,List.cons_append,
          List.length_cons,List.length_cons,Nat.succ_sub_succ_eq_sub]
        exact congrArg (List.cons (some x)) (ih xs)

theorem remaining (xs : List α) (qs : List Request) :
    (run xs qs).2 = if qs.contains .leave then [] else xs.drop qs.length := by
  induction qs generalizing xs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | leave => rw [stopped];rfl
    | next =>
      cases xs with
      | nil =>
        rw [empty,List.drop_nil]
        split <;> rfl
      | cons x xs =>
        change (run xs qs).2 =
          if (Request.next::qs).contains .leave then [] else (x::xs).drop (qs.length+1)
        rw [ih,List.contains_cons,List.drop_succ_cons]
        rfl

end Series

end JsProof.Objects.Iteration
