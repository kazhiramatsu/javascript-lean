import Test262IntlProbeRecordChange

/-!
A mixed verifyProperty sequence. Absent descriptors are tested in the heap left by earlier checks. Each present value determines the helper's trial write, readback, restoration and delete.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralProperties
open Values Objects


open IntlProbeRecord (ProbeOK Gone single other)
open GeneratorMeta (V)
open Classes.WithProperties (trip trip_probe)

abbrev Requests := List (Text × Option V)

inductive Checked (i : ObjectId) : Classes.Store → Requests → Classes.Store → Prop where
  | done : Checked i h [] h
  | absent : h.node i = some o → o.own (.string k) = none → Checked i h rest u →
      Checked i h ((k,none)::rest) u
  | present : IntlResolved.Tested i h [(k,v)] t →
      (∀ j, j ≠ i → t.node j = h.node j) → t.node i = some o → o.own (.string k) = none → Checked i t rest u →
      Checked i h ((k,some v)::rest) u

def Matches (o : Object) (rs : Requests) :=
  ∀ k expected, (k,expected) ∈ rs →
    o.own (.string k) = expected.map Descriptor.fresh ∧
      ∀ value, expected = some value → ∃ dummy, ProbeOK value dummy

theorem checked {i : ObjectId} {h : Classes.Store} {o : Object} {rs : Requests}
    (node : h.node i = some o) (unique : (rs.map Prod.fst).Nodup) (good : Matches o rs) :
    ∃ u, Checked i h rs u := by
  induction rs generalizing o h with
  | nil => exact ⟨_,.done⟩
  | cons row rest ih =>
    obtain ⟨key,expected⟩ := row
    obtain ⟨fresh,remaining⟩ := List.nodup_cons.mp unique
    obtain ⟨own,valid⟩ := good key expected (.head _)
    cases expected with
    | none =>
      obtain ⟨u,after⟩ := ih node remaining (fun _ _ hit => good _ _ (.tail _ hit))
      exact ⟨u,.absent node own after⟩
    | some v =>
      obtain ⟨dummy,ok⟩ := valid v rfl
      let t := trip h i o (.string key) v dummy true
      have step : IntlResolved.Tested i h [(key,v)] t :=
        .step ok.1 ok.2 (fun call => trip_probe call node own dummy) .done
      have installed : t.node i = some (Gone o (.string key) v dummy) :=
        Heap.node_setNode (Heap.node_setNode (Heap.node_setNode node _) _) _
      have preserved (j : ObjectId) (ne : j ≠ i) : t.node j = h.node j := by
        dsimp [t,trip]
        rw [Heap.node_setNode_other _ ne,Heap.node_setNode_other _ ne,Heap.node_setNode_other _ ne]
      have next : Matches (Gone o (.string key) v dummy) rest := by
        intro k x mem
        have ne : Key.string k ≠ Key.string key := by
          intro eq
          cases Key.string.inj eq
          apply fresh
          clear unique fresh remaining step installed preserved t own valid node ok good ih
          induction mem with
          | head => exact .head _
          | tail _ _ rec => exact .tail _ rec
        have property := good k x (.tail _ mem)
        exact ⟨(other ne).trans property.1,property.2⟩
      obtain ⟨u,after⟩ := ih installed remaining next
      exact ⟨u,.present step preserved installed (Object.own_erase _ _) after⟩

theorem Checked.preserved {h t : Classes.Store} {i j : ObjectId} {rs : Requests}
    (done : Checked i h rs t) (ne : j ≠ i) : t.node j = h.node j := by
  induction done with
  | done => rfl
  | absent _ _ _ ih => exact ih
  | present _ stable _ _ _ ih => exact ih.trans (stable _ ne)

end JsProof.Test262.IntlPluralProperties
