import FlowTemporalCalendarMaterial

/-!
The realized cell retains the sample, its allocated outer-array element
and the value supplied to the callback. The outer array stores the
elements in the order in which the literals were evaluated.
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

open TemporalTypesComposition (array array_iff array_keeps)
variable {rows : List Row}

def realize (r : TemporalInvalid.Realm) : List Row → Code S (List Cell)
  | [] => .done []
  | row::rest =>
    (material r row.sample).bind fun value =>
    (tuple r value row.label).bind fun item =>
    (realize r rest).bind fun later => .done (⟨row,item,value⟩::later)

theorem realize_iff : Runs sys (realize r rows) w cells t ↔ Evaluate r w rows cells t := by
  induction rows generalizing w cells with
  | nil => exact ⟨(fun ran => by cases ran; exact .empty),fun h => by cases h; exact .done⟩
  | cons row rows ih =>
    rw [realize,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,tail⟩
      obtain ⟨_,_,second,tail⟩ := Runs.bind_iff.mp tail
      obtain ⟨_,_,more,done⟩ := Runs.bind_iff.mp tail
      cases done
      exact .cons (material_iff.mp first) (tuple_iff.mp second) (ih.mp more)
    · intro h
      cases h with
      | cons one two more =>
        exact ⟨_,_,material_iff.mpr one,Runs.bind (tuple_iff.mpr two) (Runs.bind (ih.mpr more) .done)⟩

theorem cells_preserve (ok : Evaluate r w rows cells t) : w.extendsHeap t := by
  induction ok with
  | empty => exact World.unchanged _
  | cons made wrapped _ ih =>
    exact World.append (material_preserves made) (World.append (tuple_preserves wrapped) ih)

def literal (r : TemporalInvalid.Realm) (rows : List Row) : Code S (ObjectId × List Cell) :=
  (realize r rows).bind fun cells =>
  (array r (cells.map Cell.element)).bind fun a => .done (a,cells)

theorem literal_iff : Runs sys (literal r rows) w (a,cells) t ↔ Built r w rows cells a t := by
  rw [literal,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,items,next⟩
    obtain ⟨_,_,created,done⟩ := Runs.bind_iff.mp next
    cases done
    exact ⟨_,realize_iff.mp items,array_iff.mp created⟩
  · rintro ⟨_,made,arr⟩
    exact ⟨_,_,realize_iff.mpr made,Runs.bind (array_iff.mpr arr) .done⟩

theorem literal_preserves (ok : Built r w rows cells a t) : w.extendsHeap t := by
  obtain ⟨_,made,arr⟩ := ok
  exact World.append (cells_preserve made) (array_keeps arr)

end JsProof.Test262.TemporalCalendarComposition
