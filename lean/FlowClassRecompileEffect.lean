import FlowClassRecompileCall
import ObjectRegExpRecompileData

/-! An exception in conversion returns the converter's heap. A syntax
    rejection leaves the input slots intact. Read-only lastIndex fails
    later, with the replacement slots already committed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Recompile
open Objects
open Objects.RegExpRecompile
open Values (Text)
open OrdinaryAccess (Dispatcher Dispatches)
open Linear (machine effect sequence fetch Cell)
variable {α S : Type}
variable {port : Port α S} {r : Runtime α S}

def Trace (port : Port α S) (r : Runtime α S) (recv p f : Objects.Value)
    (m : Memory α S) (a : Exit) (t : Memory α S) : Prop :=
  VM.Trace Linear.expansion (VM.start (invoke port r recv p f) m) (VM.start (.done a) t)

theorem trace_iff (ok : Models port r) {recv p f m a t} :
    Trace port r recv p f m a t ↔ Compiled r m recv p f (a,t) :=
  VM.execution_iff.trans (invoke_iff ok)

variable {m : Memory α S} {old : Slots α}

theorem abrupt (ok : Models port r) (receiver : require m x = some i)
    (plain : m.read p = none) (fail : input r m p = some (.throwValue v,h)) (flags) :
    Trace port r x p flags m (.raised v) h :=
  (trace_iff ok).mpr (.branded receiver (.convert plain (.raised fail)))

theorem invalid_copy (ok : Models port r) (receiver : require m x = some i)
    (other : m.read p = some old) (bad : r.classify old.source old.flags = some .invalid) :
    Trace port r x p .undef m .syntaxError m :=
  (trace_iff ok).mpr (.branded receiver (.clone other rfl (.invalid bad)))

theorem partial_copy (ok : Models port r) (receiver : require m x = some i)
    (other : m.read p = some old) (valid : r.classify old.source old.flags = some (.valid rule))
    (fail : Set r.call m.heap i RegExpExec.lastKey positiveZero (.object i) 1
      (.normal false,m.heap)) :
    Trace port r x p .undef m .typeError (m.install i ⟨old.source,old.flags,rule⟩ m.heap) :=
  (trace_iff ok).mpr (compiled_iff.mp (copy_readonly receiver other valid fail))

theorem readonly_slot (ok : Models port r) (left : m.slots i = some q)
    (right : m.slots j = some old) (node : m.heap.node i = some o)
    (cursor : o.own RegExpExec.lastKey = some (.data v false false false))
    (good : r.classify old.source old.flags = some (.valid code)) :
    ∃ t, Trace port r (.object i) (.object j) .undef m .typeError t ∧
      t.heap = m.heap ∧ t.slots i = some ⟨old.source,old.flags,code⟩ ∧
      ∀ k, k ≠ i → t.slots k = m.slots k :=
  ⟨_,(trace_iff ok).mpr (compiled_iff.mp (readonly_copy r left right node cursor good)),rfl,
    here ..,fun _ ne => other _ _ _ ne⟩

end JsProof.Flow.Recompile
