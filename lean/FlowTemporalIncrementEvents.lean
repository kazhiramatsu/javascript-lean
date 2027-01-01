import FlowTemporalIncrementSpread

/-!
For the shared two-field source, the seven-step Flow trace agrees
with the complete CopyDataProperties event list for every getter
dispatcher. Both the heap and the non-heap components are fixed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


theorem spread_unique (left : Spread w i j s d t) (right : Spread w i j s d u) :
    t = u := by
  have heaps : t.heap = u.heap := by
    have eq := (left.1 TemporalWorld.refuse).symm.trans (right.1 TemporalWorld.refuse)
    exact congrArg Assign.Trace.heap (Option.some.inj eq)
  have slots := left.2.1.trans right.2.1.symm
  have symbols := left.2.2.trans right.2.2.symm
  cases t
  cases u
  dsimp only at heaps slots symbols
  cases heaps
  cases slots
  cases symbols
  rfl

theorem spread_iff (src : w.heap.node i = some (shared r s d))
    (dst : w.heap.node j = some (plain r)) (ne : i ≠ j) :
    Runs sys (spread i j) w () t ↔ Spread w i j s d t := by
  have op := spread_ok (sys:=sys) src dst ne
  have old := (TemporalIncrement.spread src dst ne).1
  constructor
  · intro ran
    exact (deterministic op ran).2 ▸ old
  · intro given
    exact spread_unique old given ▸ op

theorem spread_events (src : w.heap.node i = some (shared r s d))
    (dst : w.heap.node j = some (plain r)) (ne : i ≠ j)
    (ran : Trace (spread i j) w () t) (call : Calls S) :
    Copy.run (Assign.ordinary call) w.heap j (.object i) [] =
      some ⟨.normal (),t.heap,events j i s d⟩ :=
  ((spread_iff src dst ne).mp (trace_iff.mp ran)).1 call

def fill (i j : ObjectId) : Layout → Code S Unit
  | .direct => .done ()
  | .smallest s => define j .smallestUnit (.primitive (.text s))
  | .spread _ _ => spread i j

theorem fill_iff (src : Table r w l i d) :
    Runs sys (fill i w.heap.nodes.length l) (w.push (plain r) none) () t ↔
      Fill l (w.push (plain r) none) i w.heap.nodes.length d t := by
  cases l with
  | direct =>
    rw [fill,Runs.done_iff,and_iff_right rfl]
    exact eq_comm
  | smallest => exact define_iff
  | spread s input =>
    obtain ⟨_,node,_,ext⟩ := World.push_state w (plain r) none
    have first : w.heap.node i = some (shared r s d) := src.2.1
    exact spread_iff (ext.2 _ _ first).1 node (Nat.ne_of_lt (Heap.node_lt first))

end JsProof.Test262.TemporalIncrementComposition
