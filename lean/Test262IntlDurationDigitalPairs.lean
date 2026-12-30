import Test262IntlDurationDigitalRead
import ObjectIntlBindPair
import Test262IntlDurationPatternRun
import ObjectIntlResultEntries

/-!
Model the outer dense array, each freshly allocated pair and its record. The outer traversal preserves order. Both values of every pair are read before the implicit IteratorClose.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationDigital
open Values Objects


open Intl.Duration (Store)
open Intl.Digits.Access (literal walk plain)
open IntlDurationPattern (data)

def elements (n : Nat) (q : Request) : List Objects.Value :=
  [.object (n+1),.primitive (.text q.expected)]

def items : Nat → List Request → List Object
  | _,[] => []
  | n,q::qs => ArrayJoin.Dense.array id (elements n q) :: literal (data q.input) ::
      items (n+2) qs

def ids : Nat → List Request → List Objects.Value
  | _,[] => []
  | n,_::qs => .object n :: ids (n+2) qs

def table (rows : List Request) : Store :=
  ⟨{} :: Intl.BindPair.parent :: Intl.BindPair.proto ::
    ArrayJoin.Dense.array id (ids 4 rows) :: items 4 rows,()⟩

structure Readback (h : Store) (n : Nat) (q : Request) : Prop where
  destructuring : Intl.BindPair.Destructured h n (.object (n+1)) (.primitive (.text q.expected))
  node : h.node (n+1) = some (literal (data q.input))
  input : ∀ call ks, Intl.Digits.Access.Walk call h (n+1) (literal (data q.input)) ks

inductive Traversal (h : Store) : List Request → List Objects.Value → Prop where
  | done : Traversal h [] []
  | visit : Readback h i q → Traversal h rest vs →
      Traversal h (q::rest) (.object i::vs)

variable {rows : List Request}

theorem visit {h : Store} (chain : Intl.BindPair.Chain h) (n : Nat)
    (portion : ∀ i, h.node (i+n) = Heap.node ⟨items n rows,()⟩ i) :
    Traversal h rows (ids n rows) := by
  induction rows generalizing n with
  | nil => exact .done
  | cons q qs ih =>
    have pair := portion 0
    rw [Nat.zero_add] at pair
    have node : h.node (n+1) = some (literal (data q.input)) := by
      rw [Nat.add_comm n 1]
      exact portion 1
    refine .visit ⟨Intl.BindPair.bind chain pair,node,
      fun c ks => walk c chain.root node (plain _) ks⟩ (ih (n+2) ?_)
    intro i
    rw [← Nat.add_assoc, Nat.add_right_comm i n 2]
    exact portion (i+2)

structure Iterated (rows : List Request) : Prop where
  array : Arrays.literal none ((ids 4 rows).map some) = (table rows).node 3
  values : Intl.ResultTable.Readable (table rows) 3 (ids 4 rows)
  consumed : Traversal (table rows) rows (ids 4 rows)

theorem count (n : Nat) : (ids n rows).length = rows.length := by
  induction rows generalizing n with
  | nil => rfl
  | cons _ _ ih => rw [ids,List.length_cons,List.length_cons,ih]

theorem iterated (bound : rows.length ≤ Arrays.maxLength) : Iterated rows := by
  have small : (ids 4 rows).length ≤ Arrays.maxLength := by rw [count];exact bound
  refine ⟨?_,Iteration.Indexed.Literal.dense _
    (show (table rows).node 3 = some (ArrayJoin.Dense.array id (ids 4 rows)) from rfl) small,
    visit ⟨rfl,rfl,rfl⟩ 4 (fun _ => rfl)⟩
  rw [Arrays.literal,List.length_map,ite_eq_left small]
  rfl

end JsProof.Test262.IntlDurationDigital
