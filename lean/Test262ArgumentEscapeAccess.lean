import Test262ArgumentEscapeRealm

/-! Successful reads preserve the store. A completed assignment to the
prototype really installs the marker and cannot update an unrelated object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

open Values

variable {h t : Store} {i j : ObjectId} {k : Key} {v : V} {s : Text}

def Gets (h : Store) (i : ObjectId) (k : Key) (v : V) : Prop :=
  Get calls h i k (.object i) h.nodes.length (.normal v,h)

theorem read_iff : read h i k = some v ↔ Gets h i k v := by
  unfold Gets read
  rw [get_iff]
  constructor
  · intro ok
    cases result : Objects.get calls h i k (.object i) h.nodes.length with
    | none => rw [result] at ok; cases ok
    | some pair =>
      obtain ⟨out,t⟩ := pair
      rw [result] at ok
      cases out with
      | normal x =>
        change some x = some v at ok
        cases ok
        obtain ⟨_,_,step⟩ := get_iff.mpr result
        have saved : t = h := by
          generalize _root_.Option.map _ _ = d at step
          cases step <;> rfl
        cases saved
        rfl
      | _ => cases ok
  · intro step; rw [step]

theorem readRef_iff : readRef h i k = some j ↔ Gets h i k (.object j) := by
  rw [← read_iff,readRef]
  cases read h i k with
  | none => simp
  | some x => cases x <;> simp

theorem accepted_iff {x : Option (Outcome State Bool)} :
    accepted x = some t ↔ x = some (.normal true,t) := by
  constructor
  · intro ok
    cases x with
    | none => cases ok
    | some pair =>
      obtain ⟨out,_⟩ := pair
      cases out with
      | normal b => cases b <;> cases ok; rfl
      | _ => cases ok
  · rintro rfl; rfl

def Marked (h : Store) (i : ObjectId) (s : Text) (t : Store) : Prop :=
  Objects.Set calls h i markerKey (.primitive (.text s)) (.object i) h.nodes.length (.normal true,t)

theorem write_iff : write h i s = some t ↔ Marked h i s t := by
  rw [write,accepted_iff,Marked,set_iff]

def Updated (h : Store) (i : ObjectId) (s : Text) (t : Store) : Prop :=
  (∃ o e c, t.node i = some o ∧ o.own markerKey =
    some (.data (.primitive (.text s)) true e c)) ∧
  ∀ j, j ≠ i → t.node j = h.node j

private theorem changed (done : WriteData h markerKey (.primitive (.text s)) (.object i)
    (.normal true,t)) : Updated h i s t := by
  cases done with
  | replace node _ =>
    exact ⟨⟨_,_,_,Heap.node_setNode node _,Object.own_put ..⟩,
      fun _ ne => Heap.node_setNode_other h ne _⟩
  | create node _ _ =>
    exact ⟨⟨_,true,true,Heap.node_setNode node _,Object.own_put ..⟩,
      fun _ ne => Heap.node_setNode_other h ne _⟩

theorem Marked.updated (done : Marked h i s t) : Updated h i s t := by
  obtain ⟨hit,_,step⟩ := done
  generalize hit.map Found.descriptor = d at step
  cases step with
  | absent ok | data ok => exact changed ok

end JsProof.Test262.ArgumentEscape
