import Test262TemporalMonthIterator

/-!
ArrayBindingPattern consumes exactly two entries. No third next call is
made. The iterator is still live so IteratorClose must look up return.
That lookup misses all the way through Object.prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open Assignment
open Iteration (Indexed.Step)
variable {S : Type} {w t : World S} {r : Realm} {p : Program}
  {x y : Objects.Value} {i j : ObjectId}

def Destructure (r : Realm) (w : World S) (i : ObjectId) (x y : Objects.Value)
    (t : World S) : Prop :=
  ∃ j a b, Opened r w i j a ∧ Request r i 0 a x b ∧ Request r i 1 b y t ∧
    (∀ hooks : Closing.Hooks S, Closing.Closed hooks t.heap j (.normal ()) (.normal (),t.heap)) ∧
    w.extendsHeap t

theorem missing_return (live : EntryTools r w) (node : w.heap.node j = some (iter r))
    (enough : 4 ≤ w.heap.nodes.length) (hooks : Closing.Hooks S) :
    Closing.Closed hooks w.heap j (.normal ()) (.normal (),w.heap) := by
  obtain ⟨a,b,c,n,m,k,ab,bc,last,_,a0,b0,c0,_⟩ := live.cursor
  have absent : Search w.heap j Closing.returnKey 4 none := .parent node rfl rfl
    (.parent n a0 ab (.parent m b0 bc (.missing k c0 last)))
  exact ⟨_,⟨_,absent.mono enough,.absent⟩,rfl⟩

theorem destructure (h : EntryTools r w) (atPair : Pair r w i x y) :
    ∃ t, Destructure r w i x y t := by
  let a := w.push (iter r) none
  let b := pushResult r a x false
  let t := pushResult r b y false
  let j := w.heap.nodes.length
  have before := w.push_preserves (iter r) none
  have first : Request r i 0 a x b := pull (atPair.keep before) (by decide : 0 < 2) rfl
  have e := first.2.2.2
  have second : Request r i 1 b y t := pull ((atPair.keep before).keep e) (by decide : 1 < 2) rfl
  have after := World.append e second.2.2.2
  have total := World.append before after
  have node : t.heap.node j = some (iter r) := (after.2 _ _ (w.heap.node_allocate _)).1
  have length : 4 ≤ t.heap.nodes.length := by
    have pos : 1 ≤ w.heap.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt atPair)
    dsimp only [t,b,a,pushResult,World.push,Heap.allocate]
    rw [List.length_append,List.length_append,List.length_append]
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ pos))
  exact ⟨t,j,a,b,opened h atPair,first,second,missing_return (h.keep total) node length,total⟩

end JsProof.Test262.TemporalMonth
