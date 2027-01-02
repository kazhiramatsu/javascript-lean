import JModelIteratorCollect
import Test262IteratorTrap

/-!
Append through the individual data-property writes and the separate final length update. The last element guard supplies the bound in the single-entry case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAuditLog
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorCollect (put put_eq finish finish_eq)

def write (i : ObjectId) : Nat → List V → Code Memory Unit
  | n,[] => finish i n
  | n,v :: vs => (put i n v).bind fun _ => write i (n+1) vs

theorem write_eq (i n : Nat) (xs : List V) (h : Memory) :
    store (write i n xs) h = Iteration.Append.go i h n xs := by
  induction xs generalizing n h with
  | nil => exact finish_eq _ _ _
  | cons v vs ih =>
    rw [write,store_then,put_eq,Iteration.Append.go]
    exact continue_eq fun _ => ih _ _

def push (i : ObjectId) (xs : List V) : Code Memory Unit :=
  .read fun h => fetch (h.node i) fun o => fetch (Arrays.lengthOf o) fun
    | (n,true) => insist (decide (n + xs.length ≤ Arrays.maxLength)) (write i n xs)
    | (_,false) => .blocked "read-only log length"

theorem push_eq (i : Nat) (xs : List V) (h : Memory) :
    store (push i xs) h = Iteration.Append.push h i xs := by
  rw [push,store_read,store_fetch,Iteration.Append.push]
  apply continue_eq
  intro o
  rw [store_fetch]
  apply continue_eq
  rintro ⟨n,w⟩
  cases w with
  | false => rfl
  | true =>
    dsimp only
    rw [store_test,write_eq]

theorem push_iff : Ends (push i xs) h () t ↔ Iteration.Append.push h i xs = some t := by
  rw [relation,store_iff,push_eq]

theorem singleton (ran : Ends (write i n [v]) h () t) :
    n+1 ≤ Arrays.maxLength ∧ ∃ u, Ends (put i n v) h () u ∧ Ends (finish i (n+1)) u () t := by
  obtain ⟨⟨⟩,u,one,more⟩ := AsyncMachine.bind.mp ran
  have got : Iteration.Collect.put h i n v = some u :=
    (put_eq _ _ _ _).symm.trans (store_iff.mp (relation.mp one))
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp got
  obtain ⟨_,test,_⟩ := Assign.bind_some_iff.mp rest
  have lt : n < Arrays.maxLength := of_decide_eq_true (Bool.and_eq_true_iff.mp (guarded test)).2
  exact ⟨lt,u,one,more⟩

end JsProof.JSCert.Registered.IteratorAuditLog
