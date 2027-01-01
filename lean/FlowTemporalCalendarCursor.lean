import FlowTemporalCalendarWalk

/-!
Factor a traversal between two rows. The terminal observation belongs
only to the final suffix. Capturing the length of a non-paired input is
a separate initial operation performed just once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarComposition
open Objects Objects.Temporal TemporalCalendar
open TemporalInvalid (Site Fixture Attempt Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V num key)
open Values (Text Datum)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z : World S} {r : TemporalInvalid.Realm} {strict field : Bool}
  {i j a : ObjectId} {p : TemporalCalendar.Program} {e : TypeErrorInfo} {env : CalendarId.Host}
  {x v : V} {f : Fault} {c : Cell} {cells : List Cell} {step : Attempt}

variable {pairs : Bool} {n pos : Nat} {part : Cell → Code S Unit}
  {action : TemporalInfinity.Step S Cell} {xs ys : List Cell}

def segment (pairs : Bool) (part : Cell → Code S Unit) (a n : Nat) : Nat → List Cell → Code S Unit
  | _,[] => .done ()
  | pos,c::rest => seq (visit pairs part a n pos c) (segment pairs part a n (pos+1) rest)

theorem split_at :
    Runs sys (walk pairs part a n pos (xs ++ ys)) w () t ↔
      ∃ u, Runs sys (segment pairs part a n pos xs) w () u ∧
        Runs sys (walk pairs part a n (pos+xs.length) ys) u () t := by
  induction xs generalizing pos w with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.add_zero]
    exact ⟨fun h => ⟨_,.done,h⟩,fun ⟨_,done,tail⟩ => by cases done; exact tail⟩
  | cons x xs ih =>
    rw [List.cons_append,walk,seq_iff,segment,List.length_cons,← Nat.add_assoc,Nat.add_right_comm pos]
    constructor
    · rintro ⟨_,first,later⟩
      obtain ⟨_,middle,last⟩ := ih.mp later
      exact ⟨_,seq_iff.mpr ⟨_,first,middle⟩,last⟩
    · rintro ⟨_,earlier,last⟩
      obtain ⟨_,first,middle⟩ := seq_iff.mp earlier
      exact ⟨_,first,ih.mpr ⟨_,middle,last⟩⟩

theorem walk_append :
    Trace (walk pairs part a n pos (xs ++ ys)) w () t ↔
      ∃ u, Trace (segment pairs part a n pos xs) w () u ∧
        Trace (walk pairs part a n (pos+xs.length) ys) u () t := by
  rw [trace_iff,split_at]
  exact exists_congr fun _ => and_congr trace_iff.symm trace_iff.symm

def traverse (pairs : Bool) (part : Cell → Code S Unit) (a : ObjectId)
    (cells : List Cell) : Code S Unit :=
  seq (size (!pairs) a cells.length) (walk pairs part a cells.length 0 cells)

theorem traverse_iff (ok : TemporalTables.Implements part action) :
    Runs sys (traverse pairs part a cells) w () t ↔
      (pairs = false → Length w a cells.length) ∧ Walk pairs action a cells.length w 0 cells t := by
  rw [traverse,size_step,walk_iff ok,Bool.not_eq_true']

end JsProof.Test262.TemporalCalendarComposition
