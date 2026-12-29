import Test262EnumerateGlobalKeys

/-!
The first traversal writes markers for actual own names. The second
traversal tests the marker reached by each actual string in the literal,
including repeated values. The fresh marker storage is separate from
both immutable arrays. Prototype projections remove nonenumerable
fields that cannot affect for-in or the indexed data reads.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerateGlobalMap
open Values Objects
open Objects.Enumerate (stringsOf Created Iterated spelling)

variable {S : Type}

def factory (S : Type) : Arrays.Factory S := ⟨none,fun _ x => x⟩

theorem visits {xs : List Objects.Value} {h t u : Heap S} {i : ObjectId}
    (made : Created (factory S) h xs i t)
    (kept : ∀ o, t.node i = some o → u.node i = some o)
    (texts : ∀ v ∈ xs, ∃ s, v = spelling s) : ∃ ss, Iterated u i xs ss := by
  obtain ⟨o,node,built⟩ := made.shape
  apply Enumerate.iterate_dense (kept o node) built _ texts
  have parent : o.prototype = none := by
    unfold Arrays.literal at built
    split at built
    · cases built; rfl
    · cases built
  rw [parent]
  exact .stop

def Checks (actual expected : List Text) : Prop :=
  ∃ marked, Markers.Writes Markers.blank actual marked ∧
    ∀ name ∈ expected, Get Markers.call (Markers.world marked) 0 (.string name) (.object 0) 1
      (.normal Markers.yes,Markers.world marked)

def Verified (p : Program) : Prop :=
  ∀ (S : Type) (call : Calls S) (box : Assign.Boxing S) (h : Heap S) (id : ObjectId) (o : Object),
    h.node id = some o → Inventory o → (stringsOf true o).length ≤ Arrays.maxLength →
    ∃ out i j t actual expected,
      Enumerate.Enumerates (Enumerate.ordinary (factory S) call box) h .names (.object id) out ∧
      out.result = .normal i ∧ Created (factory S) h (stringsOf true o) i out.heap ∧
      Created (factory S) out.heap (p.map spelling) j t ∧ i ≠ j ∧
      Iterated t i (stringsOf true o) actual ∧ Iterated t j (p.map spelling) expected ∧
      Checks actual expected

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨bound,registered⟩ := Bool.and_eq_true_iff.mp ok
  intro S call box h id o hit inventory limit
  obtain ⟨out,i,ran,done,made⟩ := Enumerate.names_created hit limit (factory S) call box
  have le : (p.map spelling).length ≤ Arrays.maxLength := by
    rw [List.length_map]
    exact of_decide_eq_true bound
  obtain ⟨j,t,listing⟩ := Enumerate.create_small (factory S) out.heap le
  have literal := Enumerate.created listing
  have different : i ≠ j := by
    intro eq
    have missing := literal.fresh
    obtain ⟨a,seen,_⟩ := made.shape
    rw [← eq,seen] at missing
    cases missing
  obtain ⟨actual,left⟩ := visits (u := t) made (fun _ present => literal.preserves present) (by
    intro v mem
    obtain ⟨s,equal,_⟩ := Enumerate.selected_own mem
    exact ⟨s,equal⟩)
  obtain ⟨expected,right⟩ := visits (u := t) literal (fun _ present => present) (by
    intro v mem
    obtain ⟨s,_,eq⟩ := in_literal mem
    exact ⟨s,eq⟩)
  refine ⟨out,i,j,t,actual,expected,ran,done,made,literal,different,left,right,?_⟩
  obtain ⟨_,_,_,_,_,names⟩ := left
  obtain ⟨_,_,_,_,_,queries⟩ := right
  obtain ⟨marked,wrote,lookup⟩ := Markers.marked actual
  refine ⟨marked,wrote,?_⟩
  intro k seen
  obtain ⟨s,mem,same⟩ := in_literal ((queries k).mp seen)
  cases same
  obtain ⟨registeredKey,ordinary⟩ := known registered k mem
  exact lookup k ((names k).mpr (Enumerate.listed.mpr (inventory k registeredKey))) ordinary

end JsProof.Test262.EnumerateGlobalMap
