import FlowClassIteratorPlacement

/-! Separate allocation of ancillary cells from the result
    allocation. The empty padding specializes to ordinary fresh allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ResultAllocation
open Objects
variable {S Q R : Type} {h u t : Heap S} {i : ObjectId} {o : Object}

open IteratorResult (Created)
open Linear (Code effect sequence machine)
variable {proto : ObjectId} {v : Objects.Value} {done : Bool}

theorem created (p : Padding) (h : Heap S) (proto v done) :
    let out := place p h (IteratorResult.object proto v done)
    Created h proto v done out.1 out.2 := by
  let result := IteratorResult.object proto v done
  let first := {h with nodes := h.nodes ++ p.before}
  let next := first.allocate result
  refine ⟨?_,?_,?_,rfl⟩
  · change h.node first.nodes.length = none
    cases hit : h.node first.nodes.length with
    | none => rfl
    | some o =>
      have lt := Heap.node_lt hit
      exact False.elim ((Nat.not_lt_of_le (show h.nodes.length ≤ first.nodes.length by
        change h.nodes.length ≤ (h.nodes ++ p.before).length
        rw [List.length_append]
        exact Nat.le_add_right ..)) lt)
  · exact preserved_append next.2.nodes p.after (first.node_allocate result)
  intro j val old
  exact preserved_append next.2.nodes p.after
    (Heap.allocate_preserves (h := first) (preserved_append h.nodes p.before old) result)

def add (cells : List Object) : Code (Heap S) Unit :=
  .read fun h => .write {h with nodes := h.nodes ++ cells} (.done ())

def make (p : Padding) (proto : ObjectId) (v : Objects.Value) (done : Bool) :
    Code (Heap S) ObjectId :=
  (add p.before).bind fun _ =>
    (Linear.emit fun h => h.allocate (IteratorResult.object proto v done)).bind fun j =>
      (add p.after).bind fun _ => .done j

theorem make_iff {p} :
    Runs machine (make p proto v done) h i t ↔
      place p h (IteratorResult.object proto v done) = (i,t) := by
  rw [Linear.runs_iff]
  change some (place p h _) = some (i,t) ↔ _
  exact ⟨Option.some.inj,congrArg some⟩

theorem exact_iff :
    Runs machine (make {} proto v done) h i t ↔ IteratorResult.create h proto v done = (i,t) := by
  rw [make_iff]
  simp only [place,Heap.allocate,List.append_nil]
  rfl

theorem created_iff :
    (∃ p, Runs machine (make p proto v done) h i t) ↔ Created h proto v done i t := by
  constructor
  · rintro ⟨p,hit⟩
    have valid := created p h proto v done
    rw [make_iff] at hit
    change Created _ _ _ _ _ _ at valid
    rw [hit] at valid
    exact valid
  rintro ⟨fresh,found,preserved,rest⟩
  obtain ⟨p,hit⟩ := split_heap fresh found preserved rest
  exact ⟨p,make_iff.mpr hit⟩

end JsProof.Flow.ResultAllocation
