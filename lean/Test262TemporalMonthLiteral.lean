import Test262TemporalMonthRow

/-!
Object literals allocate the ordinary object before evaluating the
initializer arrays. Replay the intervening definitions in source order.
The final heap agrees with reserving a node for the completed table.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open ArrayCallback (indexValue)
open ArrayCallback.Dense (buffer)
open TemporalYear (Table)
open Assign (indexKey)
open Enumerate (create)
variable {S : Type} {w : World S} {r : Realm} {p : Program}

def cells (r : Realm) (row : Row) := buffer (some r.arrayProto) (row.cells.map indexValue)

theorem array (r : Realm) (w : World S) {row : Row} (ok : row.fits) :
    create (factory r) w.heap (row.cells.map indexValue) =
      some (w.heap.nodes.length,(w.push (cells r row) none).heap) := by
  have len : ((row.cells.map indexValue).map some).length ≤ Arrays.maxLength := by
    rw [List.length_map,List.length_map]
    exact ok.2
  rw [create,Arrays.literal,ite_eq_left len,List.length_map]
  rfl

-- Define a new own data property on an ordinary object literal. This
-- operation does not consult a setter on the prototype.
def define (h : Heap S) (i : ObjectId) (k : Key) (v : Objects.Value) : Option (Heap S) := do
  let o ← h.node i
  guard (o.extensible && (o.own k).isNone)
  return h.setNode i (o.put k (.fresh v))

def Rows (w : World S) (r : Realm) (p : Program) :=
  (w.push (cells r p.a) none).push (cells r p.b) none

theorem rows (w : World S) (r : Realm) (p : Program) :
    let t := Rows w r p
    w.extendsHeap t ∧ Table t r.arrayProto w.heap.nodes.length p.a.cells ∧
    Table t r.arrayProto (w.heap.nodes.length+1) p.b.cells := by
  let a := cells r p.a
  let b := cells r p.b
  let u := w.push a none
  have count : u.heap.nodes.length = w.heap.nodes.length+1 := by
    change (w.heap.nodes ++ [a]).length = _
    rw [List.length_append]
    rfl
  exact ⟨World.append (w.push_preserves a none) (u.push_preserves b none),
    Heap.allocate_preserves (w.heap.node_allocate a) b,by rw [← count]; exact u.heap.node_allocate b⟩

theorem replace (h : Heap S) (o z : Object) (tail : List Object) :
    ({h with nodes := (h.nodes ++ [o]) ++ tail} : Heap S).setNode h.nodes.length z =
       {h with nodes := (h.nodes ++ [z]) ++ tail} := by
  have put (xs : List Object) :
      ((xs ++ [o]) ++ tail).set xs.length z = (xs ++ [z]) ++ tail := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (x :: ·) ih
  unfold Heap.setNode
  rw [put]

theorem first (w : World S) (r : Realm) (p : Program) (a : Nat) :
    let t := (w.push (empty r) none).push (cells r p.a) none
    define t.heap w.heap.nodes.length (indexKey p.a.year) (.object a) =
      some (((w.push (singleton r p a) none).push (cells r p.a) none).heap) := by
  have hit := Heap.allocate_preserves (w.heap.node_allocate (empty r)) (cells r p.a)
  dsimp only
  rw [define,show ((w.push (empty r) none).push (cells r p.a) none).heap.node
    w.heap.nodes.length = some (empty r) from hit]
  exact congrArg some (replace w.heap (empty r) (singleton r p a) [cells r p.a])

theorem second (w : World S) (r : Realm) (a b : Nat) (ok : Bounds p) :
    let t := Rows (w.push (singleton r p a) none) r p
    define t.heap w.heap.nodes.length (indexKey p.b.year) (.object b) =
      some (Rows (w.push (table r p a b) none) r p).heap := by
  let o := singleton r p a
  have hit : (Rows (w.push o none) r p).heap.node w.heap.nodes.length = some o :=
    Heap.allocate_preserves (Heap.allocate_preserves (w.heap.node_allocate o) (cells r p.a))
      (cells r p.b)
  have miss : o.own (indexKey p.b.year) = none := Object.own_put_other (empty r) (distinct ok) _
  dsimp only
  rw [define,hit]
  simp only [Bind.bind, Option.bind,miss]
  have put := replace w.heap o (table r p a b) [cells r p.a,cells r p.b]
  rw [show [cells r p.a,cells r p.b] = [cells r p.a] ++ [cells r p.b] from rfl,
    ← List.append_assoc,← List.append_assoc] at put
  exact congrArg some put

end JsProof.Test262.TemporalMonth
