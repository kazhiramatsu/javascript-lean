import ObjectIteratorIndexedDrain
import ObjectAssignmentClose

/-! Three array bindings consume exactly three iterator steps. The
private dense iterator is still open after the third non-done result.
IteratorClose reads return from the ordinary prototype chain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Iteration.BindTriple
open Assignment.Closing (Closed Hooks)
open IteratorResult (doneKey valueKey)

def layout : Indexed.Layout := ⟨0,1⟩
def ops : Indexed.Ops Unit := Indexed.plain layout

structure Triple where
  first : Value
  second : Value
  third : Value

def Triple.items (r : Triple) := [r.first,r.second,r.third]
def Triple.data (r : Triple) := r.items.map some
def Triple.array (r : Triple) := Arrays.build (some layout.array) 3 r.data

-- 0 Object.prototype, 1 Array.prototype, 2 dense triple,
-- 3 Iterator.prototype, 4 ArrayIteratorPrototype, 5 iterator.
def Triple.source (r : Triple) : Indexed.World Unit :=
  Indexed.start ⟨[{},Arrays.build (some 0) 0 [],r.array,
    {prototype := some 0},{prototype := some 3},{prototype := some 4}],()⟩ 2 .value

abbrev State := Indexed.World Unit

inductive Taken : State → List Value → State → Prop where
  | done : Taken w [] w
  | more (next : Indexed.Step ops w (j,t))
      (live : Indexed.read t.heap j doneKey = some (.primitive (.flag false)))
      (item : Indexed.read t.heap j valueKey = some x)
      (tail : Taken t xs z) : Taken w (x :: xs) z

def Triple.Bound (r : Triple) :=
  Arrays.literal (some layout.array) r.data = some r.array ∧
    ∃ w : State, Taken r.source r.items w ∧ w.cursor.source = some 2 ∧
      w.cursor.index = 3 ∧
      ∀ hooks : Hooks Unit, Closed hooks w.heap 5 (.normal ()) (.normal (),w.heap)

theorem selected {w : State} (r : Triple) (i n : Nat) (v : Value)
    (found : w.heap.node 2 = some r.array) (height : w.heap.nodes.length = n+1)
    (bound : i < 3) (item : Arrays.slot r.data i = some v) :
    ops.element w 2 i = some (v,w) := by
  have own := Arrays.build_slot (xs:=r.data) (some layout.array) 3
    (show 3 ≤ Arrays.maxLength by decide)
    (Nat.lt_trans bound (show 3 < Arrays.maxLength by decide))
  rw [item] at own
  have path : Search w.heap 2 (Assign.indexKey i) (n+1) (some ⟨2,.fresh v⟩) :=
    .own found own
  have seen : Indexed.read w.heap 2 (Assign.indexKey i) = some v := by
    rw [Indexed.read,height,search_iff.mp path]
    rfl
  change (Indexed.read w.heap 2 (Assign.indexKey i)).map _ = _
  rw [seen]
  rfl

theorem bound (r : Triple) : r.Bound := by
  let w := r.source
  let x := (Indexed.emit layout (Indexed.advance w 0) r.first false).2
  let y := (Indexed.emit layout (Indexed.advance x 1) r.second false).2
  let z := (Indexed.emit layout (Indexed.advance y 2) r.third false).2
  refine ⟨rfl,z,?_,rfl,rfl,?_⟩
  · refine .more (j:=6) (t:=x) ?_ rfl rfl ?_
    · refine .emit (a:=2) (len:=3) (u:=w) (t:=Indexed.advance w 0) (v:=r.first)
        rfl rfl (by decide) (show 0 < 3 by decide) (.value ?_)
      exact selected r 0 5 r.first rfl rfl (by decide) rfl
    refine .more (j:=7) (t:=y) ?_ rfl rfl ?_
    · refine .emit (a:=2) (len:=3) (u:=x) (t:=Indexed.advance x 1) (v:=r.second)
        rfl rfl (by decide) (show 1 < 3 by decide) (.value ?_)
      exact selected r 1 6 r.second rfl rfl (by decide) rfl
    refine .more (j:=8) (t:=z) ?_ rfl rfl .done
    refine .emit (a:=2) (len:=3) (u:=y) (t:=Indexed.advance y 2) (v:=r.third)
      rfl rfl (by decide) (show 2 < 3 by decide) (.value ?_)
    exact selected r 2 7 r.third rfl rfl (by decide) rfl
  · intro hooks
    exact ⟨(.normal .undef,z.heap),get_iff.mpr rfl,rfl⟩

end JsProof.Objects.Iteration.BindTriple
