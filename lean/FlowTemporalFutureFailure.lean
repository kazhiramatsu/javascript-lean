import FlowTemporalFutureDeny

/-!
The annotation route checks the zoned spelling before resolving
the stamped input. The bag route looks up the actual calendar field
in the post-conversion world.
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


open TemporalCalendarComposition (locate locate_iff)
variable {zoned : Bool} {data : TemporalTypes.Bag}

def annotation (env : CalendarId.Host) (f : Family) (op : TemporalFuture.Op) (x : Text)
    (args : List V) (zoned : Bool) : Code S Unit :=
  seq (ensure (decide (op ≠ .construct ∧ op ≠ .withCalendar))) <|
    seq (ensure (decide (zoned = decide (f = .zonedDateTime) ∧ args = [text (stamp zoned x)]))) <|
      deny env false (stamp zoned x)

theorem annotation_iff : Runs sys (annotation env f op x args zoned) w () t ↔
    Failure env f op x w (.annotation zoned) args ∧ w = t := by
  rw [annotation,test_step,decide_eq_true_eq,test_step,decide_eq_true_eq,deny_iff]
  constructor
  · rintro ⟨⟨a,b⟩,⟨which,rfl⟩,no,rfl⟩
    exact ⟨.annotation a b which no,rfl⟩
  · rintro ⟨failure,rfl⟩
    cases failure with | annotation a b which no => exact ⟨⟨a,b⟩,⟨which,rfl⟩,no,rfl⟩

def fields (env : CalendarId.Host) (op : TemporalFuture.Op) (x : Text) :
    List V → Code S Unit
  | [arg] => seq (ensure (decide (op ≠ .construct ∧ op ≠ .withCalendar))) <|
      seq (locate (text x) true arg) (deny env true x)
  | _ => .blocked "expected one calendar property bag"

theorem fields_iff : Runs sys (fields env op x args) w () t ↔
    Failure env f op x w (.fields data) args ∧ w = t := by
  constructor
  · intro ran
    unfold fields at ran
    split at ran
    · obtain ⟨ops,rest⟩ := test_step.mp ran
      obtain ⟨left,right⟩ := of_decide_eq_true ops
      obtain ⟨_,read,call⟩ := seq_iff.mp rest
      obtain ⟨got,rfl⟩ := locate_iff.mp read
      obtain ⟨no,rfl⟩ := deny_iff.mp call
      exact ⟨.fields left right got no,rfl⟩
    · cases ran
  · rintro ⟨failure,rfl⟩
    cases failure with
    | fields left right got no =>
      exact test_step.mpr ⟨decide_eq_true ⟨left,right⟩,
        seq_iff.mpr ⟨_,locate_iff.mpr ⟨got,rfl⟩,deny_iff.mpr ⟨no,rfl⟩⟩⟩

def reject (env : CalendarId.Host) (f : Family) (op : TemporalFuture.Op)
    (x : Text) (args : List V) : Argument → Code S Unit
  | .name => name env op x args
  | .annotation z => annotation env f op x args z
  | .fields _ => fields env op x args
  | .position l d => position env f op x args l d

theorem reject_iff : Runs sys (reject env f op x args item) w () t ↔
    Failure env f op x w item args ∧ w = t := by
  cases item with
  | name => exact name_iff
  | annotation => exact annotation_iff
  | fields => exact fields_iff
  | position => exact position_iff

end JsProof.Test262.TemporalFutureComposition
