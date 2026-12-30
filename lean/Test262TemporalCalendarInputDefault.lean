import Test262TemporalCalendarInputValues

/-!
Omitting the calendar at the designated position has the same
conversion as passing undefined. A spread walks an ordinary dense
array to exhaustion without writing its elements.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendar (Cell Row Sample)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarInput (usesISO rejected)

variable {S : Type} {r : Realm} {q : Route} {i j : ObjectId} {w u t : World S}
  {a : Intrinsics} {x y : Text} {v : Payload} {strict : Bool} {f : Fault} {env : CalendarId.Host}

open TemporalConstruct (convert)

theorem split {l : List Literal} {n : Nat} (eq : n+1 = l.length) :
    ∃ a rest, l = a::rest ∧ n = rest.length := by
  cases l with
  | nil => cases eq
  | cons a l => exact ⟨_,_,rfl,Nat.succ.inj eq⟩

theorem missing_default (f : Family) (l : List Literal)
    (pos : calendarIndex f = some l.length) :
    convert (l ++ [.missing]) f = convert l f := by
  cases f <;> simp only [calendarIndex,Option.some.injEq] at pos
  all_goals try contradiction
  all_goals
    obtain ⟨a,as,e,ha⟩ := split pos
    subst l
    obtain ⟨b,l,e,hb⟩ := split ha
    subst as
    clear pos ha
    revert hb
    intro pos
    iterate 7
      try
        obtain ⟨x,rest,eq,h⟩ := split pos
        clear pos
        subst l
        revert rest
        intro l pos
    rw [List.eq_nil_of_length_eq_zero pos.symm]
    first | rfl | cases a <;> cases b <;> rfl

def Spread (w : World S) (j : ObjectId) (l : List Literal) :=
  TemporalTypes.Walk (fun _ u t => u = t) j (literals l).length w 0 (literals l) w

theorem unchanged {n start : Nat} {vs : List V}
    (walk : TemporalTypes.Walk (fun _ u t => u = t) j n w start vs t) : w = t := by
  induction walk with
  | done => rfl
  | more _ _ _ first _ ih => exact first.trans ih

theorem spread {l : List Literal}
    (items : TemporalTypes.Available w j (literals l).length 0 (literals l)) : Spread w j l := by
  have good : (literals l).all (fun _ => true) = true :=
    (Values.checked_all _ _).mpr (fun _ _ => rfl)
  obtain ⟨t,walk,_⟩ := TemporalTypes.walk (fun _ u t => u = t) (fun _ => true) items
    (fun _ _ _ _ => ⟨_,rfl,World.unchanged _⟩) good
  exact (unchanged walk).symm ▸ walk

end JsProof.Test262.TemporalCalendarInput
