import ObjectArrayCallbackTrace
import ObjectRules

/-!
Visiting an ordinary indexed property after a successful assignment
reads the value just stored. No such effect changes the already
captured method length. Covers forward and backward traversal with
the same rule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback.VisitWrite
open Values

open Assign (indexKey)
variable {S : Type} {h t : Heap S} {i n : Nat} {o : Object}
  {call : Calls S} {k : Key} {old v : Value} {e c : Bool}

theorem found {d} (node : h.node i = some o) (own : o.own k = some d) :
    Search h i k h.nodes.length (some ⟨i,d⟩) :=
  (Search.own (n:=0) node own).mono (Nat.lt_of_le_of_lt (Nat.zero_le i) (Heap.node_lt node))

theorem replace (node : h.node i = some o) (own : o.own k = some (.data old true e c))
    (ok : Set call h i k v (.object i) h.nodes.length (.normal true,t)) :
    t = h.setNode i (o.put k (.data v true e c)) := by
  have actual : Set call h i k v (.object i) h.nodes.length
       (.normal true,h.setNode i (o.put k (.data v true e c))) :=
    ⟨_,found node own,.data (.replace node own)⟩
  have same := Option.some.inj ((set_iff.mp ok).symm.trans (set_iff.mp actual))
  exact congrArg Prod.snd same

theorem preserved {j} (node : h.node i = some o) (own : o.own k = some (.data old true e c))
    (ok : Set call h i k v (.object i) h.nodes.length (.normal true,t)) (ne : j ≠ k) :
    ∃ after, t.node i = some after ∧ after.own j = o.own j := by
  rw [replace node own ok]
  exact ⟨_,Heap.node_setNode node _,Object.own_put_other o ne _⟩

theorem stored (node : h.node i = some o) (own : o.own k = some (.data old true e c))
    (ok : Set call h i k v (.object i) h.nodes.length (.normal true,t)) :
    Search t i k t.nodes.length (some ⟨i,.data v true e c⟩) := by
  rw [replace node own ok]
  exact found (Heap.node_setNode node _) (Object.own_put ..)

theorem subsequent {box convert} (node : h.node i = some o)
    (own : o.own (indexKey n) = some (.data old true e c))
    (ok : Set call h i (indexKey n) v (.object i) h.nodes.length (.normal true,t))
    (m : ArraySearch.Method) :
    ArraySearch.probe (ArraySearch.ordinary call box convert) m t i n =
      some (.normal (some v),t) := by
  have search := stored node own ok
  let a := ArraySearch.ordinary call box convert
  have seen : a.has t i (indexKey n) = some (.normal true,t) := by
    change (Objects.search t i (indexKey n) t.nodes.length).map _ = _
    rw [search.run]; rfl
  have read : a.get t i (indexKey n) = some (.normal v,t) :=
    get_iff.mp ⟨_,search,.data⟩
  change ArraySearch.probe a _ _ _ _ = _
  by_cases includeHole : m = .includes
  · rw [includeHole,ArraySearch.includes_get,ArraySearch.read,read]; rfl
  · rw [ArraySearch.present includeHole seen,ArraySearch.read,read]; rfl

theorem event_slot {q : Loop S} {s pos tick box convert}
    (base : q.ops.base = ArraySearch.ordinary call box convert)
    (node : h.node q.receiver = some o)
    (own : o.own (indexKey (q.window.index pos)) = some (.data old true e c))
    (write : Set call h q.receiver (indexKey (q.window.index pos)) v
      (.object q.receiver) h.nodes.length (.normal true,t))
    (ran : q.tick t s pos = some tick) :
    tick.event.slot = .normal (some v) ∧
      tick.event.call = q.callFor s (q.window.index pos) v := by
  obtain ⟨⟨out,next⟩,probe,_,log⟩ := tick_iff.mp ran
  rw [Loop.probe,base,subsequent node own write] at probe
  cases probe
  rw [log]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.ArrayCallback.VisitWrite
