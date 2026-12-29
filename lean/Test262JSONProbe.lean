import Test262FieldProbe
import Test262JSONGetter

/-! verifyProperty for an enumerable, writable, configurable own
data member. The helper performs a distinct trial write, readback,
rollback and deletion. A caller can also request descriptor restoration. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONProbe
open Objects
open Values (Text)
open GeneratorMeta (V)

variable {S : Type}

def Post (restore : Bool) (erased : Heap S) (i : ObjectId) (blank : Object)
    (k : Key) (old : V) (out : Heap S) : Prop :=
  if restore then
    ∃ restored, Objects.Properties.Applied blank k (.full (.fresh old)) restored ∧
      out = erased.setNode i restored ∧ restored.own k = some (.fresh old)
  else out = erased

def Tested (calls : Calls S) (restore : Bool) (h : Heap S) (i : ObjectId)
    (k : Key) (old trial : V) (out : Heap S) : Prop :=
  old ≠ trial ∧ ∃ original ready restored erased blank,
    h.node i = some original ∧ original.own k = some (.fresh old) ∧
    Get calls h i k (.object i) 1 (.normal old,h) ∧ Properties.Enumerates h i k ∧
    Properties.WriteProbe calls h i k old trial true ready ∧
    ready.node i = some restored ∧ restored.own k = some (.fresh old) ∧
    Properties.delete ready i k = some (.normal true,erased) ∧
    erased.node i = some blank ∧ blank.own k = none ∧
    Post restore erased i blank k old out

theorem tested {h : Heap S} {i o name old trial expected}
    (node : h.node i = some o) (own : o.own (.string name) = some (.fresh old))
    (extensible : o.extensible = true)
    (pick : Classes.Fields.trial expected old = some trial) (calls : Calls S) (restore : Bool) :
    ∃ out, Tested calls restore h i (.string name) old trial out ∧
      out.extra = h.extra ∧ (∀ j, j ≠ i → out.node j = h.node j) := by
  let k := Key.string name
  let first := o.put k (.fresh trial)
  let changed := h.setNode i first
  let back := first.put k (.fresh old)
  let ready := changed.setNode i back
  let blank := back.erase k
  let erased := ready.setNode i blank
  have present : changed.node i = some first := Heap.node_setNode node _
  have wrote : first.own k = some (.fresh trial) := o.own_put _ _
  have restored : ready.node i = some back := Heap.node_setNode present _
  have again : back.own k = some (.fresh old) := first.own_put _ _
  have attempts : Properties.WriteProbe calls h i k old trial true ready :=
    ⟨changed,trial,⟨_,.own node own,.data (.replace node own)⟩,
      ⟨_,.own present wrote,.data⟩,(Properties.same_iff _ _).mpr rfl,
      .inl ⟨rfl,⟨_,.own present wrote,.data (.replace present wrote)⟩⟩⟩
  obtain ⟨deleted,last,gone⟩ := Properties.delete_present restored again rfl
  have after : ∃ out, Post restore erased i blank k old out ∧
      out.extra = erased.extra ∧ (∀ j, j ≠ i → out.node j = erased.node j) := by
    cases restore with
    | false => exact ⟨erased,rfl,rfl,fun _ _ => rfl⟩
    | true =>
      let final := blank.put k (.fresh old)
      have applyFinal : Objects.Properties.Applied blank k (.full (.fresh old)) final := by
        apply Objects.Properties.define_iff.mp
        exact (Objects.Properties.create_iff gone).mpr ⟨rfl,extensible,rfl⟩
      exact ⟨erased.setNode i final,⟨final,applyFinal,rfl,blank.own_put _ _⟩,
        rfl,fun _ ne => Heap.node_setNode_other _ ne _⟩
  obtain ⟨out,post,localState,frame⟩ := after
  refine ⟨out,⟨Classes.Fields.trial_different pick,o,ready,back,erased,blank,node,own,
    ⟨_,.own node own,.data⟩,.own node own rfl,attempts,restored,again,deleted,last,gone,post⟩,
    localState,?_⟩
  intro j ne
  rw [frame j ne]
  exact (Heap.node_setNode_other ready ne blank).trans
    ((Heap.node_setNode_other changed ne back).trans (Heap.node_setNode_other h ne first))

end JsProof.Test262.JSONProbe
