import FlowTemporalCalendarCells

/-!
Evaluate the optional constructor and the complete array in the order
chosen by the source. Recover the context of every successful setup by
uniqueness of all three outputs and of the post-state.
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

open TemporalInvalidComposition (setup_iff setup_preserves)

def prepare (r : TemporalInvalid.Realm) (p : TemporalCalendar.Program) :
    Code S (ObjectId × ObjectId × List Cell) :=
  if p.early then
    (TemporalInvalidComposition.setup r p.binding).bind fun i =>
    (literal r p.rows).bind fun rows => .done (i,rows)
  else
    (literal r p.rows).bind fun rows =>
    (TemporalInvalidComposition.setup r p.binding).bind fun i => .done (i,rows)

theorem prepare_iff : Runs sys (prepare r p) w (i,j,cells) t ↔ Setup r p w i j cells t := by
  rw [prepare]
  constructor
  · intro ran
    cases h : p.early with
    | true =>
      rw [h,ite_eq_left rfl,Runs.bind_iff] at ran
      obtain ⟨_,_,start,later⟩ := ran
      obtain ⟨⟨_,_⟩,_,arr,done⟩ := Runs.bind_iff.mp later
      cases done
      exact .early h (setup_iff.mp start) (literal_iff.mp arr)
    | false =>
      rw [h,ite_eq_right Bool.false_ne_true,Runs.bind_iff] at ran
      obtain ⟨⟨_,_⟩,_,arr,later⟩ := ran
      obtain ⟨_,_,start,done⟩ := Runs.bind_iff.mp later
      cases done
      exact .late h (literal_iff.mp arr) (setup_iff.mp start)
  · intro h
    cases h with
    | early eq start arr =>
      rw [ite_eq_left eq]
      exact Runs.bind (setup_iff.mpr start) (Runs.bind (literal_iff.mpr arr) .done)
    | late eq arr start =>
      rw [ite_eq_right (by rw [eq]; decide)]
      exact Runs.bind (literal_iff.mpr arr) (Runs.bind (setup_iff.mpr start) .done)

theorem prepare_preserves (ok : Setup r p w i j cells t) : w.extendsHeap t := by
  cases ok with
  | early _ start arr => exact World.append (setup_preserves start) (literal_preserves arr)
  | late _ arr start => exact World.append (literal_preserves arr) (setup_preserves start)

theorem context (host : CalendarId.Host) (live : Global r e p.site w) (ok : Checked p)
    (made : Setup r p w i j cells t) :
    Context r e p i t ∧ Available t j cells ∧ Valid host p.field p.fault t cells := by
  obtain ⟨_,_,_,_,start,stored,built,data,_⟩ := setup host live ok
  obtain ⟨eq,rfl⟩ := TemporalWorld.deterministic (sys := TemporalWorld.system)
    (prepare_iff.mpr made) (prepare_iff.mpr start)
  cases eq
  exact ⟨stored,built,data⟩

end JsProof.Test262.TemporalCalendarComposition
