import FlowClassLinearScope
import FlowIndexedRead
import ObjectArrayIteratorBody

/-! Adapt ordinary indexed data reads to a cursor and mutable heap.
    Key iteration omits the element read. Entry iteration allocates a pair. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.IndexedLoop
open Objects (ObjectId Key Heap)
open Objects.Iteration
open Objects.Iteration.Indexed (Layout World Kind)
open Objects.IteratorResult (doneKey valueKey)
open Linear (effect sequence machine Code Cell emit)
variable {S : Type}

def storage : Cell (World S) (Heap S) where
  get w := w.heap
  put w h := {w with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def read (i : ObjectId) (k : Key) : Code (World S) Objects.Value :=
  storage.embed (IndexedRead.read i k)

theorem read_effect (i k) (w : World S) :
    effect (read i k) w = (Indexed.read w.heap i k).map (fun v => (v,w)) := by
  rw [read,Cell.embedded,IndexedRead.read_effect,storage]
  cases Indexed.read w.heap i k <;> rfl

def measure (i : ObjectId) : Code (World S) Nat :=
  (read i Objects.Assign.lengthKey).bind fun
    | .primitive (.number n) =>
      .done (Objects.ArraySearch.toLength (Objects.ArraySearch.truncate n))
    | _ => .blocked "length must be numeric"

theorem measure_effect (i) (w : World S) :
    effect (measure i) w = (Indexed.size w.heap i).map (fun n => (n,w)) := by
  rw [measure,sequence,read_effect,Indexed.size]
  rcases Indexed.read w.heap i Objects.Assign.lengthKey with _|((_ | _ | _ | _ | _ | _) | _ | _)
    <;> rfl

def pick (p : Layout) (i : ObjectId) (n : Nat) : Indexed.Kind → Code (World S) Objects.Value
  | .key => .done (Indexed.number n)
  | .value => read i (Objects.Assign.indexKey n)
  | .entry => (read i (Objects.Assign.indexKey n)).bind fun v => emit (Indexed.pack p n v)

theorem pick_effect (p i n k) (w : World S) :
    effect (pick p i n k) w = Indexed.select (Indexed.plain p) i n w k := by
  cases k with
  | key => rfl
  | value => exact read_effect ..
  | entry =>
    rw [pick,sequence,read_effect,Indexed.select]
    dsimp only [Indexed.plain]
    cases Indexed.read w.heap i (Objects.Assign.indexKey n) <;> rfl

end JsProof.Flow.IndexedLoop
