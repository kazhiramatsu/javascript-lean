import FlowTemporalMatrixWalk

/-!
A binding pattern uses a finite segment, without an extra next when the
last binding is initialized. IteratorClose is then checked on the actual
iterator object.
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

abbrev Plan := TemporalDense.Program

def take (r : Host) (i k : Nat) (xs : List V) : Plan S :=
  segment r.prior i id (fun _ => skip) k xs

theorem take_iff : Pass (take r i k vs) w a t b ↔ TemporalMatrix.Take r i k vs w t ∧ b = a := by
  induction vs generalizing k w with
  | nil =>
    rw [take,segment,skip_iff]
    constructor
    · rintro ⟨rfl,eq⟩; exact ⟨.done,eq⟩
    · rintro ⟨h,eq⟩; cases h; exact ⟨rfl,eq⟩
  | cons x xs ih =>
    rw [take,segment,seq_iff]
    constructor
    · rintro ⟨m,l,read,rest⟩
      obtain ⟨yes,rfl⟩ := yield_iff.mp read
      obtain ⟨u,d,empty,last⟩ := seq_iff.mp rest
      obtain ⟨rfl,rfl⟩ := skip_iff.mp empty
      obtain ⟨tail,eq⟩ := ih.mp last
      exact ⟨.step yes tail,eq⟩
    · rintro ⟨h,eq⟩
      cases h with
      | step yes tail => exact ⟨_,_,yield_iff.mpr ⟨yes,rfl⟩,seq_iff.mpr
          ⟨_,_,skip_iff.mpr ⟨rfl,rfl⟩,ih.mpr ⟨tail,eq⟩⟩⟩

theorem take_append : Pass (take r i k (xs ++ ys)) w a t b ↔
    ∃ u l, Pass (take r i k xs) w a u l ∧ Pass (take r i (k + xs.length) ys) u l t b :=
  segment_append

def pattern (r : Host) (i : ObjectId) (xs : List V) : Plan S :=
  capture fun w _ =>
    seq (start r.prior i)
      (after (take r i 0 xs) fun t _ => TemporalMatrix.Closes t w.heap.nodes.length)

theorem pattern_iff :
    Pass (pattern r i vs) w a t b ↔ TemporalMatrix.Pattern r i vs w t ∧ b = a := by
  rw [pattern,capture_iff,seq_iff]
  constructor
  · rintro ⟨m,l,begin,rest⟩
    obtain ⟨opened,rfl⟩ := start_iff.mp begin
    obtain ⟨steps,closed⟩ := after_iff.mp rest
    obtain ⟨values,eq⟩ := take_iff.mp steps
    exact ⟨⟨m,opened,values,closed⟩,eq⟩
  · rintro ⟨⟨m,opened,values,closed⟩,eq⟩
    exact ⟨m,_,start_iff.mpr ⟨opened,rfl⟩,after_iff.mpr ⟨take_iff.mpr ⟨values,eq⟩,closed⟩⟩

end JsProof.Test262.TemporalMatrixComposition
