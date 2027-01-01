import FlowTemporalMatrixOptions

/-!
The option bag, copy of the date argument and returned duration each
receive the next id in the current heap. Commit the copied calendar to
its new id before any option getter runs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

open TemporalDistance (Copy request)
open TemporalMerge (put)
variable {z : DateValue} {call : TemporalDistance.Call} {d : Shift.Amount}

def copy (r : Host) (c : Context) (z : DateValue) (j : ObjectId) : Plan S :=
  seq (expect (TemporalFields.create r.prototype (z.payload c.p.kind)) j) <|
    after (update fun w a => (w,put a j c.p.system)) fun t b => At r.host c.p z t b j

theorem copy_iff : Pass (copy r c z j) w a t b ↔ Copy r c z w a j t b := by
  rw [copy,seq_iff]
  constructor
  · rintro ⟨m,h,ran,rest⟩
    obtain ⟨alloc,rfl⟩ := expect_iff.mp ran
    obtain ⟨made,fresh⟩ := TemporalFields.create_iff.mp alloc
    obtain ⟨step,held⟩ := after_iff.mp rest
    have commit := update_iff.mp step
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj commit
    exact ⟨made,fresh,rfl,held⟩
  · rintro ⟨made,fresh,rfl,held⟩
    exact ⟨t,_,expect_iff.mpr ⟨TemporalFields.create_iff.mpr ⟨made,fresh⟩,rfl⟩,
      after_iff.mpr ⟨update_iff.mpr rfl,held⟩⟩

def argument (r : Host) (c : Context) (z : DateValue) : Plan S :=
  capture fun w _ => copy r c z w.heap.nodes.length

theorem argument_iff : Pass (argument r c z) w a t b ↔ ∃ j, Copy r c z w a j t b := by
  rw [argument,capture_iff,copy_iff]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨j,h⟩
    rw [← creation_id h.create]
    exact h

def finish (r : Host) (d : Shift.Amount) : Plan S :=
  capture fun w _ => duration r.prior d w.heap.nodes.length

theorem finish_iff :
    Pass (finish r d) w a t b ↔
      (∃ i, TemporalBoundary.NewSpan r.prior d w i t ∧ TemporalBoundary.Span r.prior d t i) ∧
        b = a := by
  rw [finish,capture_iff,duration_iff]
  constructor
  · rintro ⟨made,eq⟩
    exact ⟨⟨_,made,made.span⟩,eq⟩
  · rintro ⟨⟨i,made,_⟩,eq⟩
    rw [← creation_id made.create]
    exact ⟨made,eq⟩

theorem fresh (one : Pass (argument r c z) w a t b)
    (two : Pass (argument r c z) w a u l) : t = u ∧ b = l := by
  obtain ⟨i,h⟩ := argument_iff.mp one
  obtain ⟨j,f⟩ := argument_iff.mp two
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.create.symm.trans f.create))
  exact ⟨rfl,h.new.trans f.new.symm⟩

end JsProof.Test262.TemporalMatrixComposition
