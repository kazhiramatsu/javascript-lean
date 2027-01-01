import FlowTemporalCalendarCall
import FlowTemporalTablesChoice

/-!
Build the optional calendar record once per row and reuse its identity
for all comparison orders. At a split between attempts both plans see
the very same argument and the exact intermediate world.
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

open TemporalTables (Implements sequence_iff sequence_append preserves_series)
variable {xs ys : List Attempt}

theorem calls : Implements (S := S) (request strict r e env p i x v) (Call strict r e env p i x v) :=
  fun {_ _ _ _} => request_iff

def attempts (strict : Bool) (r : TemporalInvalid.Realm) (e : TypeErrorInfo)
    (env : CalendarId.Host) (p : TemporalCalendar.Program) (i : ObjectId) (x v : V)
    (xs : List Attempt) : Code S Unit :=
  Flow.Series.compile (request strict r e env p i x v) xs

theorem attempts_iff : Runs sys (attempts strict r e env p i x v xs) w () t ↔
    TemporalInfinity.Sequence (Call strict r e env p i x v) xs w t :=
  sequence_iff calls

theorem attempts_append : Trace (attempts strict r e env p i x v (xs ++ ys)) w () t ↔
    ∃ u, Trace (attempts strict r e env p i x v xs) w () u ∧
      Trace (attempts strict r e env p i x v ys) u () t := sequence_append

def body (strict : Bool) (r : TemporalInvalid.Realm) (e : TypeErrorInfo) (env : CalendarId.Host)
    (p : TemporalCalendar.Program) (i : ObjectId) (c : Cell) : Code S Unit :=
  seq (unpack c.value c.row.label c.element) <|
  (arg r c.value p.fields).bind fun v =>
    attempts strict r e env p i c.value v p.attempts

theorem body_iff : Runs sys (body strict r e env p i c) w () t ↔ Body strict r e env p i c w t := by
  rw [body,seq_iff,Body]
  constructor
  · rintro ⟨_,read,next⟩
    obtain ⟨got,rfl⟩ := unpack_iff.mp read
    obtain ⟨_,_,made,ran⟩ := Runs.bind_iff.mp next
    exact ⟨got,_,_,arg_iff.mp made,attempts_iff.mp ran⟩
  · rintro ⟨got,_,_,made,ran⟩
    exact ⟨_,unpack_iff.mpr ⟨got,rfl⟩,Runs.bind (arg_iff.mpr made) (attempts_iff.mpr ran)⟩

theorem body_preserves (ran : Body strict r e env p i c w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,made,calls⟩ := ran
  exact World.append (arg_preserves made) (preserves_series request_preserves calls)

end JsProof.Test262.TemporalCalendarComposition
