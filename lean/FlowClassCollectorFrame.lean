import FlowClassCollectorFile

/-! In the reachable domain, the regex cursor and the log length are distinct writable canonical Number slots. Retain the bound on the accumulated log and the position within the input. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.RegExpExec (lastKey)
open Objects.PostTest (Action)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpCursor (Invoked argument)
open RegExpSteps (ops)
open StringScripts (World)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n j atPos : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text}

def Slot (h : World) (i : ObjectId) (k : Key) (n : Nat) :=
  ∃ o, h.node i = some o ∧ o.own k = some (Arrays.lengthDesc n true)

structure Layout (q : Loop) (h : World) (pos : Nat) : Prop where
  separate : q.log.id ≠ q.receiver.id
  last : Slot h q.receiver.id lastKey pos
  length : Slot h q.log.id lengthKey (cursor h)
  safe : cursor h ≤ Arrays.maxLength
  within : pos ≤ q.input.length

theorem Slot.allocate {k : Key} (read : Slot h i k n) (o : Object) :
    Slot (h.allocate o).2 i k n := by
  obtain ⟨p,node,own⟩ := read
  exact ⟨p,Heap.allocate_preserves node o,own⟩

theorem Slot.update {k : Key} (read : Slot h i k n) (ne : i ≠ j) (o : Object) :
    Slot (h.setNode j o) i k n := by
  obtain ⟨p,node,own⟩ := read
  exact ⟨p,(h.node_setNode_other ne o).trans node,own⟩

theorem Layout.allocate (ready : Layout q h n) (o : Object) :
    Layout q (h.allocate o).2 n :=
  ⟨ready.separate,ready.last.allocate o,ready.length.allocate o,ready.safe,ready.within⟩

theorem Layout.length_safe (ready : Layout q h n) : cursor h ≤ 2^53 :=
  Nat.le_trans ready.safe (by decide)

end JsProof.Test262.RegExpCollect.CollectionFlow
