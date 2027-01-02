import FlowClassCollectorStart

/-! The canonical lastIndex slot admits a direct own read and a successful data write that cannot disturb the separate log. -/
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

theorem Slot.read (known : Slot h i lastKey n) :
    get ops.getter h i lastKey (.object i) ops.fuel =
      some (.normal (.primitive (.number (.ofNat n))),h) := by
  obtain ⟨o,node,own⟩ := known
  exact get_iff.mp ⟨_,.own (d := Arrays.lengthDesc n true) node own,.data⟩

theorem Layout.rewrite (known : Layout q h atPos) (small : n ≤ q.input.length) :
    ∃ t, RegExpCore.write ops q.receiver.id n h = some (.normal true,t) ∧
      Layout q t n ∧ cursor t = cursor h := by
  obtain ⟨o,node,own⟩ := known.last
  let next := o.put lastKey (Arrays.lengthDesc n true)
  refine ⟨h.setNode q.receiver.id next,?_,?_,rfl⟩
  · have fuel : ops.fuel = 3 := rfl
    rw [RegExpCore.write,Objects.set,fuel,Objects.search,node]
    dsimp only
    rw [own]
    change writeData h lastKey _ (.object q.receiver.id) = _
    rw [writeData,node]
    dsimp only
    rw [Object.replacement,own]
    rfl
  · exact ⟨known.separate,⟨next,Heap.node_setNode node next,o.own_put ..⟩,
      known.length.update known.separate next,known.safe,small⟩

end JsProof.Test262.RegExpCollect.CollectionFlow
