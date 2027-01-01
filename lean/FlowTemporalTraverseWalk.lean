import FlowTemporalMatrixWalk

/-!
An executable normal form for finite indexed loops. Each observation
advances the iterator and allocates the iterator-result record. A
body builds its output itself and can inspect all previous allocations.
The premise on a body is local to one item at an arbitrary extension.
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

abbrev Step (α S : Type) := α → World S → Calendars → Option (World S × Calendars)

def Models (body : α → TemporalDense.Program S) (act : Step α S)
    (all : List α) (w : World S) (a : Calendars) :=
  ∀ x ∈ all, ∀ u l, Extension w a u l →
    ∃ t b, act x u l = some (t,b) ∧ Pass (body x) u l t b ∧ Extension u l t b

variable {body : α → TemporalDense.Program S} {act : Step α S} {base : World S} {tags : Calendars}

def consume (r : Host) (cell : α → V) (act : Step α S) :
    List α → World S → Calendars → Option (World S × Calendars)
  | [],w,a => some (result r.prior w .undef true,a)
  | x::xs,w,a => do
    let (u,l) ← act x (result r.prior w (cell x) false) a
    consume r cell act xs u l

theorem consume_exact (total : Models body act all base tags)
    (table : Table r.prior w i (all.map cell)) (ext : Extension base tags w a)
    (here : (all.map cell).drop k = xs.map cell) (within : ∀ x ∈ xs, x ∈ all) :
    ∃ t b, consume r cell act xs w a = some (t,b) ∧
      Pass (walk r i cell body k xs) w a t b ∧ Extension w a t b := by
  induction xs generalizing k w a with
  | nil =>
    obtain ⟨done,_,_⟩ := ended.mp (canonical_stop a table here)
    refine ⟨_,_,rfl,?_,same done.kept a⟩
    rw [walk,seq_iff,segment,List.length_nil,Nat.add_zero]
    exact ⟨w,a,skip_iff.mpr ⟨rfl,rfl⟩,stop_iff.mpr ⟨done,rfl⟩⟩
  | cons x xs ih =>
    rw [List.map_cons] at here
    obtain ⟨pull,_,_⟩ := yielded.mp (canonical_yield a table here)
    have first := same pull.kept a
    obtain ⟨u,l,actual,step,hold⟩ := total x (within x List.mem_cons_self) _ _ (ext.trans first)
    have kept := first.trans hold
    obtain ⟨t,b,finish,tail,last⟩ := ih (table.keep kept.kept) (ext.trans kept)
      (TemporalBoundary.Dense.position here).2.2 (fun y h => within y (.tail _ h))
    exact ⟨t,b,Assign.bind_some_iff.mpr ⟨_,actual,finish⟩,
      walk_step.mpr ⟨_,_,_,pull,step,tail⟩,kept.trans last⟩

end JsProof.Test262.TemporalTraversal
