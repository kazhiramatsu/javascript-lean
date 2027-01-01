import FlowTemporalTraverseArray
import FlowTemporalMatrixTake

/-!
A finite destructuring pattern takes exactly its requested values.
Unlike a loop, there is no terminal done read. Close checks that
neither the iterator nor either prototype supplies return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTraversal
open Objects Objects.Temporal
open GeneratorMeta (V)
open TemporalMerge (Calendars)
open TemporalDistance (Host)
open TemporalDay (Extension same)
open TemporalMatrixComposition (loop walk walk_step)
open TemporalBoundary.Dense (Table result)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i : ObjectId} {r : Host} {k : Nat} {all xs : List α} {cell : α → V}

def take (r : Host) : List V → World S → World S
  | [],w => w
  | v::vs,w => take r vs (result r.prior w v false)

theorem take_exact {vs ys : List V} (table : Table r.prior w i vs)
    (here : vs.drop k = ys) (a : Calendars) :
    Pass (TemporalMatrixComposition.take r i k ys) w a (take r ys w) a ∧
      w.extendsHeap (take r ys w) := by
  induction ys generalizing k w with
  | nil => exact ⟨skip_iff.mpr ⟨rfl,rfl⟩,World.unchanged _⟩
  | cons v vs ih =>
    have reply := (yielded.mp (canonical_yield a table here)).1
    obtain ⟨rest,kept⟩ := ih (table.keep reply.kept) (TemporalBoundary.Dense.position here).2.2
    exact ⟨seq_iff.mpr ⟨_,_,yield_iff.mpr ⟨reply,rfl⟩,seq_iff.mpr
      ⟨_,_,skip_iff.mpr ⟨rfl,rfl⟩,rest⟩⟩,World.append reply.kept kept⟩

def readValues (r : Host) (vs : List V) (w : World S) :=
  take r vs (w.push {prototype := some r.iterProto} none)

theorem pattern_exact {vs : List V} {p : TemporalMerge.Params}
    (ready : TemporalMatrix.Ready r p w) (table : Table r.prior w i vs) (a : Calendars) :
    Pass (TemporalMatrixComposition.pattern r i vs) w a (readValues r vs w) a ∧
      w.extendsHeap (readValues r vs w) := by
  have make := create_iterator a ready.methods table
  have start := (start_iff.mp make).1
  obtain ⟨steps,kept⟩ := take_exact (r:=r) (k:=0) (table.keep start.kept) List.drop_zero a
  have keep := World.append start.kept kept
  have node := w.heap.node_allocate {prototype := some r.iterProto}
  have close := TemporalMatrix.close (ready.keep keep) (kept.2 _ _ node).1
  exact ⟨capture_iff.mpr (seq_iff.mpr ⟨_,_,make,after_iff.mpr ⟨steps,close⟩⟩),keep⟩

end JsProof.Test262.TemporalTraversal
