import FlowTemporalDenseArray

/-!
Resolve the inherited iterator, allocate it, then resolve next on the
new receiver. The plan computes the receiver id from the current heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

def start (r : Host) (i : ObjectId) : Program S :=
  capture fun w _ =>
    before (fun _ _ => r.calls r.valuesId = true ∧ r.calls r.nextId = true) <|
      probe i (.symbol 2) (.object r.valuesId) <|
        seq (expect (TemporalWorld.allocate {prototype := some r.iterProto}) w.heap.nodes.length)
          (probe w.heap.nodes.length (key "next") (.object r.nextId)
            (check fun t _ => w.extendsHeap t))

theorem start_iff :
    Pass (start r i) w a t b ↔ Opened r w i t ∧ b = a := by
  rw [start,capture_iff,before_iff,probe_iff,seq_iff]
  constructor
  · rintro ⟨call,seen,u,l,ran,rest⟩
    obtain ⟨step,rfl⟩ := expect_iff.mp ran
    obtain ⟨_,alloc⟩ := TemporalWorld.allocate_iff.mp step
    obtain ⟨read,last⟩ := probe_iff.mp rest
    obtain ⟨ex,rfl,rfl⟩ := check_iff.mp last
    exact ⟨⟨call,seen,alloc.symm,read,ex⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h.callable,h.lookup,t,_,
      expect_iff.mpr ⟨TemporalWorld.allocate_iff.mpr ⟨rfl,h.iterator.symm⟩,rfl⟩,
      probe_iff.mpr ⟨h.method,check_iff.mpr ⟨h.kept,rfl,rfl⟩⟩⟩

theorem create_iterator (a : Calendars) (methods : Methods r w) (h : Table r w i vs) :
    Pass (start r i) w a (w.push {prototype := some r.iterProto} none) a := by
  obtain ⟨u,opened⟩ := opened methods h
  rw [← opened.iterator]
  exact start_iff.mpr ⟨opened,rfl⟩

end JsProof.Test262.TemporalDense
