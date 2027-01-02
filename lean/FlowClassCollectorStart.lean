import FlowClassCollectorFrame

/-! Initial allocation supplies a fresh log, disjoint from the already allocated matcher. Allocating the expected array preserves both fields. -/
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

def emptyLog := Arrays.build (some 1) 0 []

theorem start_layout (p : Program) : Layout (start p).1 (start p).2 0 := by
  let pair := RegExpCursor.create p.source initial
  have rx : pair.2.node pair.1.id = some StringFlags.literal :=
    (RegExpCursor.allocated p.source initial).2.1
  have index : Slot pair.2 pair.1.id lastKey 0 := ⟨_,rx,rfl⟩
  have empty : cursor pair.2 = 0 := rfl
  refine ⟨Ne.symm (Nat.ne_of_lt (Heap.node_lt rx)),index.allocate emptyLog,?_,?_,Nat.zero_le _⟩
  · change Slot (pair.2.allocate emptyLog).2 _ _ (cursor pair.2)
    rw [empty]
    exact ⟨emptyLog,pair.2.node_allocate emptyLog,rfl⟩
  · change cursor pair.2 ≤ Arrays.maxLength
    rw [empty];exact Nat.zero_le _

theorem prepared_layout (ready : Prepared p i h) : Layout (start p).1 h 0 ∧ cursor h = 0 := by
  obtain ⟨o,_,alloc,_⟩ := ready
  have sane := (start_layout p).allocate o
  have zero : cursor ((start p).2.allocate o).2 = 0 := rfl
  rw [alloc] at sane zero
  exact ⟨sane,zero⟩

end JsProof.Test262.RegExpCollect.CollectionFlow
