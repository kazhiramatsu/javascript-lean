import Test262IntlDurationTemporalRead
import Test262IntlDurationTemporalArgument

/-!
Consume the array of records through the shared array iterator. Destructuring reads the named operand before durationLike. A distinct slot is reserved per row for each receiver, plain record, and Temporal argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTemporal
open Values Objects


open Intl.Duration (Record Store)
open Intl.Digits.Access (literal walk plain)
open Intl.Options (field)
open IntlDurationPattern (data)

def projected (n : Nat) : Operand → Objects.Value
  | .object _ => .object (n+2)
  | .string s => .primitive (.text s)

def fieldsAt (text : Bool) (n : Nat) (row : Row) : Intl.Digits.Access.Entries :=
  [(Read.label text,projected n row.operand),("durationLike",.object (n+1))]

def items (text : Bool) : Nat → List Row → List Object
  | _,[] => []
  | n,q::qs => literal (fieldsAt text n q) :: literal (data q.fields) ::
    {prototype:=some 0} :: items text (n+3) qs

def identities : Nat → List Row → List Objects.Value
  | _,[] => []
  | n,_::qs => .object n :: identities (n+3) qs

def tableStore (text : Bool) (rows : List Row) : Store :=
  ⟨{} :: ArrayJoin.Dense.array id (identities 2 rows) :: items text 2 rows,()⟩

structure Picked (text : Bool) (h : Store) (n : Nat) (q : Row) : Prop where
  receiver : h.node n = some (literal (fieldsAt text n q))
  bound : ∀ call, Intl.Digits.Access.Walk call h n (literal (fieldsAt text n q))
    [Read.label text,"durationLike"]
  first : ∀ call, Get call h n (field (Read.label text)) (.object n) 1
    (.normal (projected n q.operand),h)
  second : ∀ call, Get call h n (field "durationLike") (.object n) 1 (.normal (.object (n+1)),h)
  record : h.node (n+1) = some (literal (data q.fields))
  input : ∀ call, Intl.Digits.Access.Walk call h (n+1) (literal (data q.fields))
    (Intl.Duration.order.map Intl.Duration.Axis.name)
  temporal : h.node (n+2) = some {prototype:=some 0}

inductive Traversal (parts text : Bool) (h : Store) : List Row → List Objects.Value → Prop where
  | done : Traversal parts text h [] []
  | visit : Picked text h i q → Equivalent parts text q d → Traversal parts text h qs vs →
      Traversal parts text h (q::qs) (.object i::vs)

variable {rows : List Row} {parts text : Bool}

theorem visit {h : Store} (root : h.node 0 = some {}) (n : Nat)
    (portion : ∀ i, h.node (i+n) = Heap.node ⟨items text n rows,()⟩ i)
    (ok : rows.all (matchesInput parts text) = true) : Traversal parts text h rows (identities n rows) := by
  induction rows generalizing n with
  | nil => exact .done
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨d,equiv⟩ := equivalent ok.1
    have pair : h.node n = some (literal (fieldsAt text n q)) := by
      have seen := portion 0
      rw [Nat.zero_add] at seen
      exact seen
    have node : h.node (n+1) = some (literal (data q.fields)) := by
      rw [Nat.add_comm n 1]
      exact portion 1
    refine .visit ⟨pair,fun c => walk c root pair (plain _) _,?_,?_,node,
      fun c => walk c root node (plain _) _,?_⟩ equiv (ih (n+3) ?_ ok.2)
    · intro call
      refine ⟨_,.own pair (d:=.fresh (projected n q.operand)) ?_,.data⟩
      cases text <;> rfl
    · intro call
      exact ⟨_,.own pair (Object.own_put ..),.data⟩
    · rw [Nat.add_comm n 2]
      exact portion 2
    · intro i
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact portion (i+3)

structure Batch (parts text : Bool) (rows : List Row) : Prop where
  live : 0 < rows.length
  array : Arrays.literal none ((identities 2 rows).map some) = (tableStore text rows).node 1
  values : Intl.ResultTable.Readable (tableStore text rows) 1 (identities 2 rows)
  consumed : Traversal parts text (tableStore text rows) rows (identities 2 rows)

theorem count (n : Nat) : (identities n rows).length = rows.length := by
  induction rows generalizing n with
  | nil => rfl
  | cons _ _ ih => rw [identities,List.length_cons,List.length_cons,ih]

theorem batch (bound : 0 < rows.length ∧ rows.length ≤ Arrays.maxLength)
    (ok : rows.all (matchesInput parts text) = true) : Batch parts text rows := by
  have small : (identities 2 rows).length ≤ Arrays.maxLength := by rw [count];exact bound.2
  refine ⟨bound.1,?_,Iteration.Indexed.Literal.dense _
    (show (tableStore text rows).node 1 = some (ArrayJoin.Dense.array id (identities 2 rows)) from rfl)
    small, visit rfl 2 (fun _ => rfl) ok⟩
  rw [Arrays.literal,List.length_map,ite_eq_left small]
  rfl

end JsProof.Test262.IntlDurationTemporal
