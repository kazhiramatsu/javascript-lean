import ObjectTemporalNumberHook

/-!
The Number result preempts toString. Only three observations of the
conversion operations are needed. They constrain no other lookup,
getter or method, including any throwing fallback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.NumberHook
open Values (Text Number)
open Objects.Conversion

variable {S : Type} {q : Hook} {w t : World S}

theorem early {M : Type} {op : Operations M} {h u t : Heap M}
    {sym : SymbolId} {i fn : ObjectId} {n : Number}
    (miss : op.get h i (.symbol sym) = some (.normal .undef,h))
    (get : op.get h i valueOfKey = some (.normal (.object fn),u))
    (callable : op.callable u (.object fn) = true)
    (call : op.call u (.object fn) (.object i) [] = some (.normal (.primitive (.number n)),t)) :
    Exotic.FromObject op sym h i (some .number) (.normal (.primitive (.number n)),t) :=
  .fallback miss rfl (.immediate (.called get callable call))

def Observed (q : Hook) (w : World S) (log : Log) (t : World S) (after : Log) : Prop :=
  Exotic.Converts (ops q w.heap.nodes.length) q.symbol (listen w log) (some .number)
    (.object q.receiver) (.normal (.primitive (.number q.result)),listen t after)

def events (q : Hook) : Log := [.read q.label,.call q.label]

theorem observed (h : Ready q w) (log : Log) :
    Observed q w log (w.push {} none) (log ++ events q) := by
  let op := ops q w.heap.nodes.length
  have callable : op.callable (expected q (listen w log)) (.object w.heap.nodes.length) = true :=
    decide_eq_true rfl
  have call : op.call (expected q (listen w log)) (.object w.heap.nodes.length)
      (.object q.receiver) [] = some (.normal (.primitive (.number q.result)),done q (listen w log)) := by
    unfold op
    dsimp only [ops]
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩]
    rfl
  have first := early (op := op) (get_iff.mp (exoticMissing h log))
    (get_iff.mp (accessed h log)) callable call
  have eq : done q (listen w log) = listen (w.push {} none) (log ++ events q) := by
    unfold done expected listen events
    rw [List.append_assoc]
    rfl
  rw [eq] at first
  exact first

theorem exactLog {log after : Log} (h : Ready q w) (seen : Observed q w log t after) :
    after = log ++ events q ∧ t.heap.nodes = (w.push {} none).heap.nodes := by
  have eq := Exotic.Converts.unique seen (observed h log)
  exact ⟨congrArg (fun out => out.2.extra) eq,congrArg (fun out => out.2.nodes) eq⟩

end JsProof.Objects.Temporal.NumberHook
