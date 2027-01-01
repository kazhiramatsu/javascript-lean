import FlowTemporalFutureArguments
import FlowTemporalCalendarHost
import FlowTemporalAccessorInput
import FlowTemporalTextEntry

/-!
Check that the actual host rejects the offending calendar form.
Constructor arguments before and after the calendar still undergo
the normal literal conversion in the profile's Exact domain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
variable {trial : Trial} {item : Argument} {first : Bool} {op : TemporalFuture.Op}
   {l d : List Literal} {field : Bool} {trials : List Trial} {xs : List Text}


open TemporalCalendarComposition (resolves resolves_iff)
open TemporalTextComposition (pick pick_iff)

def deny (env : CalendarId.Host) (field : Bool) (x : Text) : Code S Unit :=
  ensure (!(resolves env field x))

theorem deny_iff : Runs sys (deny env field x) w () t ↔
    (¬ CalendarId.Accepts env field x) ∧ w = t := by
  rw [deny,ensure_iff,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr (not_congr resolves_iff) Iff.rfl

def position (env : CalendarId.Host) (f : Family) (op : TemporalFuture.Op) (x : Text) (args : List V)
    (l d : List Literal) : Code S Unit :=
  seq (ensure (decide (op = .construct ∧ calendarIndex f = some l.length))) <|
  seq (ensure (decide (args = literals l ++ text x :: literals d))) <|
    (pick (TemporalAccessorComposition.construct ⟨f,l ++ .missing::d⟩)).bind fun _ =>
      deny env true x

theorem position_iff : Runs sys (position env f op x args l d) w () t ↔
    Failure env f op x w (.position l d) args ∧ w = t := by
  rw [position,test_step,decide_eq_true_eq,test_step,decide_eq_true_eq,Runs.bind_iff]
  constructor
  · rintro ⟨⟨ctor,index⟩,rfl,_,_,created,last⟩
    obtain ⟨made,rfl⟩ := pick_iff.mp created
    obtain ⟨no,rfl⟩ := deny_iff.mp last
    exact ⟨.position ctor index (TemporalAccessorComposition.construct_iff.mp made) no,rfl⟩
  · rintro ⟨failure,rfl⟩
    cases failure with
    | position ctor index made no =>
      exact ⟨⟨ctor,index⟩,rfl,_,_,pick_iff.mpr
        ⟨TemporalAccessorComposition.construct_iff.mpr made,rfl⟩,deny_iff.mpr ⟨no,rfl⟩⟩

def name (env : CalendarId.Host) (op : TemporalFuture.Op) (x : Text) (args : List V) : Code S Unit :=
  seq (ensure (decide (op = .withCalendar ∧ args = [text x]))) (deny env true x)

theorem name_iff : Runs sys (name env op x args) w () t ↔
    Failure env f op x w .name args ∧ w = t := by
  rw [name,test_step,decide_eq_true_eq,deny_iff]
  constructor
  · rintro ⟨⟨op,rfl⟩,no,rfl⟩
    exact ⟨.name op no,rfl⟩
  · rintro ⟨failure,rfl⟩
    cases failure with | name eq no => exact ⟨⟨eq,rfl⟩,no,rfl⟩

end JsProof.Test262.TemporalFutureComposition
