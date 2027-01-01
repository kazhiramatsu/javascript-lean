import FlowTemporalTraverseWalk

/-!
Canonical array and iterator construction. The projection is a
passing Flow execution with the same output world and calendar store.
Unused slot-map entries and the next symbol counter follow the push
operation, even where other successful traces allow hidden variations.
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

variable {body : α → TemporalDense.Program S} {act : Step α S} {base : World S} {tags : Calendars}

def opened (r : Host) (cell : α → V) (act : Step α S) (all : List α)
    (w : World S) (a : Calendars) :=
  consume r cell act all (w.push {prototype := some r.iterProto} none) a

theorem opened_exact (total : Models body act all base tags)
    (methods : TemporalBoundary.Dense.Methods r.prior w)
    (table : Table r.prior w i (all.map cell)) (ext : Extension base tags w a) :
    ∃ t b, opened r cell act all w a = some (t,b) ∧
      Pass (loop r i cell body all) w a t b ∧ Extension w a t b := by
  have make := create_iterator a methods table
  have first := same (start_iff.mp make).1.kept a
  obtain ⟨t,b,done,ran,last⟩ := consume_exact (xs:=all) (k:=0) total
    (table.keep first.kept) (ext.trans first) List.drop_zero (fun _ h => h)
  exact ⟨t,b,done,seq_iff.mpr ⟨_,_,make,ran⟩,first.trans last⟩

def iterate (r : Host) (cell : α → V) (act : Step α S) (all : List α)
    (w : World S) (a : Calendars) :=
  opened r cell act all (w.push (TemporalChain.dense r.prior.host (all.map cell)) none) a

def repeated (r : Host) (cell : α → V) (body : α → TemporalDense.Program S) (all : List α) :
    TemporalDense.Program S :=
  choose fun i => seq (array r.prior (all.map cell) i) (loop r i cell body all)

theorem iterate_exact (total : Models body act all w a)
    (methods : TemporalBoundary.Dense.Methods r.prior w)
    (fits : (all.map cell).length ≤ Arrays.maxLength) :
    ∃ t b, iterate r cell act all w a = some (t,b) ∧
      Pass (repeated r cell body all) w a t b ∧ Extension w a t b := by
  obtain ⟨made,_,_⟩ := canonical_array.mp (allocate r.prior w a fits)
  have ex := same made.2.2 a
  obtain ⟨t,b,done,ran,last⟩ := opened_exact (r:=r) total
    (methods.keep ex.kept) made.2.1 ex
  exact ⟨t,b,done,choose_iff.mpr ⟨_,seq_iff.mpr ⟨_,_,array_iff.mpr ⟨made,rfl⟩,ran⟩⟩,
    ex.trans last⟩

end JsProof.Test262.TemporalTraversal
