import ObjectEnumerateLiteral
import Test262TemporalTableRun
import Test262TemporalMonthLiteral

/-!
A literal reserves its own identity before evaluating a field initializer.
The fresh object may already be followed by arbitrarily many array literals
when the next data property is installed.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable.Literal
open Objects Objects.Temporal
open TemporalMonth (Realm define replace)
open Enumerate.Indexed (Earlier fresh_append)
open Assign (indexKey)
variable {S : Type} {r : Realm} {w : World S} {id : α → Nat}
  {xs : List α} {x : α} {lo : Nat}

def add (w : World S) (os : List Object) :=
  os.foldl (fun u o => u.push o none) w

theorem keep (w : World S) (os : List Object) : w.extendsHeap (add w os) := by
  induction os generalizing w with
  | nil => exact w.unchanged
  | cons o os ih => exact World.append (w.push_preserves o none) (ih _)

theorem heap (w : World S) (os : List Object) :
    (add w os).heap = { w.heap with nodes := w.heap.nodes ++ os } := by
  induction os generalizing w with
  | nil => simp [add]
  | cons o os ih =>
    change (add (w.push o none) os).heap = _
    rw [ih]
    change ({w.heap with nodes := (w.heap.nodes ++ [o]) ++ os} : Heap S) = _
    rw [List.append_assoc]; rfl

theorem snoc (w : World S) (os : List Object) (o : Object) :
    add w (os ++ [o]) = (add w os).push o none := by
  induction os generalizing w with
  | nil => rfl
  | cons a _ ih => exact ih (w.push a none)

def atTable (r : Realm) (w : World S) (id : α → Nat) (val : α → Objects.Value)
    (xs : List α) (os : List Object) :=
  add (w.push (source r id val xs) none) os

theorem present (r : Realm) (w : World S) (id : α → Nat) (val : α → Objects.Value)
    (xs : List α) (os : List Object) :
    (atTable r w id val xs os).heap.node w.heap.nodes.length =
      some (source r id val xs) :=
  ((keep _ os).2 _ _ (w.heap.node_allocate _)).1

theorem install (r : Realm) (w : World S) (val : α → Objects.Value) (os : List Object)
    (prev : Earlier id lo xs) (ord : lo ≤ id x) (small : id x < Arrays.maxLength) :
    define (atTable r w id val xs os).heap w.heap.nodes.length
      (indexKey (id x)) (val x) =
      some (atTable r w id val (xs ++ [x]) os).heap := by
  obtain ⟨missing,put⟩ := fresh_append (some r.objectProto) val prev ord small
  rw [define,present]
  simp only [Bind.bind,Option.bind,source,missing]
  change some (Heap.setNode (atTable r w id val xs os).heap w.heap.nodes.length
    ((source r id val xs).put (indexKey (id x)) (.fresh (val x)))) = _
  rw [atTable,heap,atTable,heap,source,put]
  exact congrArg some (replace w.heap _ _ os)

inductive Fields (eval : α → Heap S → Heap S → Prop) (i : ObjectId)
    (id : α → Nat) (val : α → Objects.Value) :
    List α → Heap S → Heap S → Prop where
  | done : Fields eval i id val [] h h
  | step {x : α} {xs : List α} : eval x h t →
      define t i (indexKey (id x)) (val x) = some u →
      Fields eval i id val xs u v →
      Fields eval i id val (x::xs) h v

end JsProof.Test262.TemporalTable.Literal
