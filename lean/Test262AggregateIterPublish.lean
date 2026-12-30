import Test262AggregateIterDrain
import ObjectBoxing

/-!
For each feasible array length, the consumed values become own array slots, a final hidden errors property is installed, and the second call with an omitted input throws before iterator acquisition. The numeric counter stays exactly representable for all these executions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

structure Saved (h t : Store) (items : List V) : Prop where
  made : Published arrayRoot firstId h items (.normal (.object firstId),t)
  stored : ∃ o, t.node firstId = some o ∧ o.own errorsKey = some (hidden (.object h.nodes.length))
  array : ∃ o, t.node h.nodes.length = some o ∧ Arrays.lengthOf o = some (items.length,true) ∧
    ∀ i, i < Arrays.maxLength →
      o.own (Assign.indexKey i) = (Arrays.slot (items.map some) i).map Descriptor.fresh
  preserved : ∀ i o, i ≠ firstId → h.node i = some o → t.node i = some o
  same : t.extra = h.extra

theorem save {h : Store} {items : List V} (bound : items.length ≤ Arrays.maxLength)
    (ok : h.node firstId = some (ErrorRender.make proto message)) :
    ∃ t, Saved h t items := by
  let array := Arrays.build (some arrayRoot) (items.map some).length (items.map some)
  let slot := (ErrorRender.make proto message).put errorsKey (hidden (.object h.nodes.length))
  let after := (h.allocate array).2
  have literal : Arrays.literal (some arrayRoot) (items.map some) = some array := by
    rw [Arrays.literal,ite_eq_left (by rw [List.length_map];exact bound)]
  have len := (Arrays.literal_length literal).1
  rw [List.length_map] at len
  have fresh : h.nodes.length ≠ firstId := (Nat.ne_of_lt (Heap.node_lt ok)).symm
  have old := Heap.allocate_preserves ok array
  have made : ErrorCause.Defined firstId errorsKey (.object h.nodes.length)
      after (.normal (),after.setNode firstId slot) := by
    refine ⟨_,old,?_,?_,rfl⟩ <;> cases message <;> rfl
  obtain ⟨_,stored,desc,frame,same⟩ := made.result
  exact ⟨_,⟨_,_,literal,made,rfl⟩,⟨_,stored,desc⟩,⟨array,
    (frame _ fresh).trans (h.node_allocate array),len,Arrays.literal_slot literal⟩,
    fun i _ ne earlier => (frame i ne).trans (Heap.allocate_preserves earlier array),same⟩

def AbsentInput (sc : Scenario) (h : Store) :=
  (∀ r : Boxing.Realm Memory, Boxing.run r h .valueOf .undef = some ⟨.typeError,h,[]⟩) ∧
  ErrorSequence.invoke (ops sc) (ErrorCause.ordinary (dispatch sc)) (dispatch sc)
    h ctor .undef .undef missing =
    some (.typeError,(h.allocate (ErrorRender.make proto none)).2)

structure Counted (n : Nat) (t : Store) : Prop where
  executed : run (.counter (n+1)) (n+1) = some (.normal (.object firstId),t)
  split : ∃ a, Drained (active (n+1)) a n ∧ Saved a t (List.replicate n .undef)
  count : t.extra.count = n+1
  entries : t.extra.values = logged 0 n
  calls : t.extra.calls = .iterator :: events n
  supported : t.extra.unsupported = false
  absent : AbsentInput (.counter (n+1)) t

theorem counted_all (n : Nat) (small : n ≤ Arrays.maxLength) : ∃ t, Counted n t := by
  obtain ⟨a,ran,done⟩ := expanded n
  have size : (List.replicate n (Objects.Value.undef)).length ≤ Arrays.maxLength := by
    rw [List.length_replicate]; exact small
  have node := done.kept firstId (ErrorRender.make proto none) rfl
  obtain ⟨t,saved⟩ := save size node
  have count : t.extra.count = n+1 := by
    rw [saved.same,done.count,(acquire _).2.2.1,Nat.zero_add]
  have atCtor := saved.preserved ctor constructor (by decide) (done.kept _ _ rfl)
  have hit : Get (dispatch (.counter (n+1))) t ctor (varKey "prototype") (.object ctor) 1
      (.normal (.object proto),t) := ⟨_,.own atCtor rfl,.data⟩
  refine ⟨t,?_,⟨_,done,saved⟩,count,?_,?_,?_,?_,omitted _ _ hit⟩
  · refine run_iff.mpr (.normal (ErrorAbrupt.absent _ _ _) (.normal (ErrorCause.install_iff.mp rfl) ?_))
    refine Assign.bind_some_iff.mpr ⟨_,ran.run ?_,finish_iff.mpr saved.made⟩
    rw [List.length_replicate];exact Nat.lt_succ_self _
  · rw [saved.same,done.values];rfl
  · rw [saved.same,done.calls];rfl
  · rw [saved.same,done.same];rfl
  · exact fun r => (Boxing.nullish r t (Or.inl rfl)).2.2

end JsProof.Test262.AggregateIter
