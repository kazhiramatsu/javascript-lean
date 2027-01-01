import FlowTemporalCalendarBody

/-!
Paired rows use the iterator's per-pull length observation. Unpaired
rows use a captured length. Both read the indexed property from the
current heap before starting the callback.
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

open TemporalInvalidComposition (test_step read_step)
open TemporalWorld (slot)
open TemporalTables (Implements)
variable {pairs : Bool} {n pos : Nat} {part : Cell → Code S Unit}
  {action : TemporalInfinity.Step S Cell}

def size (pairs : Bool) (a n : Nat) : Code S Unit :=
  if pairs then slot a Assign.lengthKey (num n) else .done ()

theorem size_step {code : Code S Unit} : Runs sys (seq (size pairs a n) code) w () t ↔
    (pairs = true → Length w a n) ∧ Runs sys code w () t := by
  cases pairs with
  | true =>
    rw [size,ite_eq_left rfl,read_step]
    exact and_congr_left' ⟨fun h _ => h,fun h => h rfl⟩
  | false =>
    rw [size,ite_eq_right Bool.false_ne_true,seq_iff]
    constructor
    · rintro ⟨_,done,rest⟩
      cases done
      exact ⟨(fun h => by cases h),rest⟩
    · exact fun h => ⟨_,.done,h.2⟩

def visit (pairs : Bool) (part : Cell → Code S Unit) (a n pos : Nat) (c : Cell) : Code S Unit :=
  seq (size pairs a n) (TemporalTables.visit Cell.element part a n pos c)

theorem visit_iff (ok : Implements part action) :
    Runs sys (visit pairs part a n pos c) w () t ↔
      (pairs = true → Length w a n) ∧ pos < n ∧
      IntrinsicOwn.Reads w.heap a (Assign.indexKey pos) c.element ∧ action c w t := by
  rw [visit,size_step,TemporalTables.visit_iff ok,TemporalInfinity.element,and_assoc]

def walk (pairs : Bool) (part : Cell → Code S Unit) (a n : Nat) : Nat → List Cell → Code S Unit
  | pos,[] => seq (size pairs a n) (ensure (decide (pos = n)))
  | pos,c::rest => seq (visit pairs part a n pos c) (walk pairs part a n (pos+1) rest)

theorem walk_iff (ok : Implements part action) :
    Runs sys (walk pairs part a n pos cells) w () t ↔ Walk pairs action a n w pos cells t := by
  induction cells generalizing pos w with
  | nil =>
    rw [walk,size_step,ensure_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨size,rfl,rfl⟩; exact .done size
    · intro h; cases h with | done size => exact ⟨size,rfl,rfl⟩
  | cons c cells ih =>
    rw [walk,seq_iff]
    constructor
    · rintro ⟨_,first,later⟩
      obtain ⟨size,lt,read,ran⟩ := (visit_iff ok).mp first
      exact .more size lt read ran (ih.mp later)
    · intro h
      cases h with
      | more size lt read ran later =>
        exact ⟨_,(visit_iff ok).mpr ⟨size,lt,read,ran⟩,ih.mpr later⟩

theorem walk_preserves (ok : TemporalTables.Preserves action)
    (h : Walk pairs action a n w pos cells t) : w.extendsHeap t := by
  induction h with
  | done => exact World.unchanged _
  | more _ _ _ ran _ ih => exact World.append (ok ran) ih

end JsProof.Test262.TemporalCalendarComposition
