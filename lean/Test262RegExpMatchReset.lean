import Test262RegExpMatchCapture
import ObjectFrame

/-! A valueOf object supplies the starting index. Reassigning the
original lastIndex after iterator creation changes only that receiver.
All properties of the cloned matcher and its generator are preserved. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchSnapshot
open Objects
open Values (Datum)
open StringScripts (World getter)
open RegExpMatch
open RegExpExec (lastKey)
open RegExpMatchReject (put written)

def indexed (x : Literal) (before : Datum) : Option (Site Body) := do
  let (i,t) ← fields x.realm.heap
    [(Conversion.valueOfKey,.method ⟨none,.give (.atom (.datum before))⟩)]
  let h ← put t literalId lastKey (.object i)
  return regular x.pattern {x.realm with heap := h}

def change (q : RegExpMatchAll.Result) (h : World) (d : Datum) : Option World :=
  if q.matcher.id ≠ literalId ∧ q.id ≠ literalId then put h literalId lastKey (.primitive d)
  else none

theorem committed (ok : put h i k v = some t) : Commit h k v (.object i) t := by
  rcases (written ok).effects with no | ⟨a,w,e⟩ | ⟨_,_,_,_,_,_,e⟩
  · cases no
  · cases e;exact w
  · cases e

theorem other {h t : World} (step : Commit h k v (.object i) t) (ne : j ≠ i) : t.node j = h.node j := by
  obtain ⟨_,old,d,eq,_,_,rfl⟩ := step
  cases eq
  exact Heap.node_setNode_other _ ne _

structure Changed (q : RegExpMatchAll.Result) (h : World) (d : Datum) (t : World) : Prop where
  wrote : Objects.Set getter h literalId lastKey (.primitive d) (.object literalId) 3
    (.normal true,t)
  readBack : Get getter t literalId lastKey (.object literalId) 3 (.normal (.primitive d),t)
  matcher : t.node q.matcher.id = h.node q.matcher.id
  generator : t.node q.id = h.node q.id
  allOthers : ∀ i, i ≠ literalId → t.node i = h.node i

theorem changed (ok : change q h d = some t) : Changed q h d t := by
  unfold change at ok
  split at ok
  next ne =>
    have c := committed ok
    exact ⟨written ok,get_iff.mpr (c.read_back getter _ 2),
      other c ne.1,other c ne.2,fun _ diff => other c diff⟩
  next => cases ok

end JsProof.Test262.RegExpMatchSnapshot
