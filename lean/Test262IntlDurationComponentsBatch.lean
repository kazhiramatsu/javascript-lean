import Test262IntlDurationComponentsHalf
import ObjectIntlResultTable
import ObjectArrayLiteralIterator

/-!
The object pattern visits numericValue, fractionalDigits and duration in that order even though the first two are stored in the opposite order. Each row and each nested bag have separate identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open Intl.Duration (Store)
open Intl.Digits.Access (literal walk plain)
open Intl.Options (field)
open IntlDurationPattern (data)

def fieldsAt (n : Nat) (q : Half) : Intl.Digits.Access.Entries :=
  [("fractionalDigits",.primitive (.number (.ofNat q.width))),
    ("numericValue",.primitive (.number (numeric q))),("duration",.object (n+1))]

def items : Nat → List Half → List Object
  | _,[] => []
  | n,q::qs => literal (fieldsAt n q) :: literal (data q.input) :: items (n+2) qs

def identities : Nat → List Half → List Objects.Value
  | _,[] => []
  | n,_::qs => .object n :: identities (n+2) qs

def store (rows : List Half) : Store :=
  ⟨{} :: ArrayJoin.Dense.array id (identities 2 rows) :: items 2 rows,()⟩

structure Picked (h : Store) (n : Nat) (q : Half) : Prop where
  receiver : h.node n = some (literal (fieldsAt n q))
  bound : ∀ call, Intl.Digits.Access.Walk call h n (literal (fieldsAt n q))
    ["numericValue","fractionalDigits","duration"]
  number : ∀ call, Get call h n (field "numericValue") (.object n) 1
    (.normal (.primitive (.number (numeric q))),h)
  width : ∀ call, Get call h n (field "fractionalDigits") (.object n) 1
    (.normal (.primitive (.number (.ofNat q.width))),h)
  bag : ∀ call, Get call h n (field "duration") (.object n) 1 (.normal (.object (n+1)),h)
  record : h.node (n+1) = some (literal (data q.input))
  input : ∀ call, Intl.Digits.Access.Walk call h (n+1) (literal (data q.input))
    (Intl.Duration.order.map Intl.Duration.Axis.name)

inductive Traversal (h : Store) : List Half → List Objects.Value → Prop where
  | done : Traversal h [] []
  | visit : Picked h i q → Truncated q → Traversal h qs vs →
      Traversal h (q::qs) (.object i::vs)

variable {rows : List Half}

theorem visit {h : Store} (root : h.node 0 = some {}) (n : Nat)
    (portion : ∀ i, h.node (i+n) = Heap.node ⟨items n rows,()⟩ i)
    (ok : rows.all checkHalf = true) : Traversal h rows (identities n rows) := by
  induction rows generalizing n with
  | nil => exact .done
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have pair : h.node n = some (literal (fieldsAt n q)) := by
      have seen := portion 0
      rw [Nat.zero_add] at seen
      exact seen
    have node : h.node (n+1) = some (literal (data q.input)) := by
      rw [Nat.add_comm n 1]
      exact portion 1
    refine .visit ⟨pair,fun c => walk c root pair (plain _) _,?_,?_,?_,node,
      fun c => walk c root node (plain _) _⟩ (truncated ok.1) (ih (n+2) ?_ ok.2)
    · intro call
      exact ⟨_,.own pair (d:=.fresh (.primitive (.number (numeric q)))) rfl,.data⟩
    · intro call
      exact ⟨_,.own pair (d:=.fresh (.primitive (.number (.ofNat q.width)))) rfl,.data⟩
    · intro call
      exact ⟨_,.own pair (Object.own_put ..),.data⟩
    · intro i
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact portion (i+2)

structure Batch (rows : List Half) : Prop where
  live : 0 < rows.length
  array : Arrays.literal none ((identities 2 rows).map some) = (store rows).node 1
  values : Intl.ResultTable.Readable (store rows) 1 (identities 2 rows)
  consumed : Traversal (store rows) rows (identities 2 rows)

theorem count (n : Nat) : (identities n rows).length = rows.length := by
  induction rows generalizing n with
  | nil => rfl
  | cons _ _ ih => rw [identities,List.length_cons,List.length_cons,ih]

def checkRows (rows : List Half) :=
  decide (0 < rows.length ∧ rows.length ≤ Arrays.maxLength) && rows.all checkHalf

theorem batch (ok : checkRows rows = true) : Batch rows := by
  rw [checkRows,Bool.and_eq_true,decide_eq_true_eq] at ok
  have small : (identities 2 rows).length ≤ Arrays.maxLength := by rw [count];exact ok.1.2
  refine ⟨ok.1.1,?_,Iteration.Indexed.Literal.dense _
    (show (store rows).node 1 = some (ArrayJoin.Dense.array id (identities 2 rows)) from rfl)
    small, visit rfl 2 (fun _ => rfl) ok.2⟩
  rw [Arrays.literal,List.length_map,ite_eq_left small]
  rfl

end JsProof.Test262.IntlDurationComponents
