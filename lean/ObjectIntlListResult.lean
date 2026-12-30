import ObjectIntlListCursor

/-!
Lift one user-code iteration into the shared captured iterator
protocol. Only the nonterminal case reads value. Both branches read
done from the returned object and preserve the surrounding heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.StringList.User
open Values (Text)
open Assignment.Closing (Hooks)
open Keyed.Constructor (doneKey valueKey)
open Iteration (Moved)
open ArrayJoin (item)
variable {xs : Items} {i : Nat} {h : Memory} {o : Object}

theorem returned {k : Key} {v : Value} (ops : Hooks Nat)
    (field : o.own k = some (.fresh v)) (h : Memory) :
    Iteration.read ops k (h.allocate o).2 h.nodes.length = (.ok v,(h.allocate o).2) := by
  have seen : Get ops.call (h.allocate o).2 h.nodes.length k (.object h.nodes.length) 1
      (.normal v,(h.allocate o).2) :=
    ⟨_,.own (Heap.node_allocate h o) field,.data⟩
  have room := Nat.le_trans (Nat.succ_pos _) (Heap.node_lt (Heap.node_allocate h o))
  rw [Iteration.read,get_iff.mp (seen.mono room)]
  rfl

theorem Cursor.halted (c : Cursor xs i h) (miss : item xs i = none) :
    Moved (hooks xs) true record h (.exhausted,(h.allocate complete).2) := by
  refine .complete (obj:=h.nodes.length) (s:=(h.allocate complete).2) ?_ ?_
  · have invoked : Keyed.Constructor.call (hooks xs) h record.iterator [] record.method =
        next xs h := rfl
    rw [Iteration.advance,invoked,next,c.counter,miss];rfl
  · rw [Iteration.done,returned (o:=complete) (v:=.primitive (.flag true)) _ rfl]
    rfl

theorem Cursor.yielded {x} (c : Cursor xs i h) (hit : item xs i = some x) :
    Moved (hooks xs) true record h
      (.item (text x),((tick h i).allocate (delivered x)).2) := by
  let t := ((tick h i).allocate (delivered x)).2
  refine .yielded (obj:=(tick h i).nodes.length) (s:=t) (t:=t) ?_ ?_ ?_
  · have invoked : Keyed.Constructor.call (hooks xs) h record.iterator [] record.method =
        next xs h := rfl
    rw [Iteration.advance,invoked,next,c.counter,hit];rfl
  · exact show Iteration.done (hooks xs) t (tick h i).nodes.length = _ from by
      unfold t Iteration.done
      rw [returned (o:=delivered x) (v:=.primitive (.flag false)) _ rfl]
      rfl
  · exact returned (k:=valueKey) (o:=delivered x) (hooks xs) (v:=text x) rfl (tick h i)

end JsProof.Objects.Intl.StringList.User
