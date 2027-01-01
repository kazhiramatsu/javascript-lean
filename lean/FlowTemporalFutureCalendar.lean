import FlowTemporalFutureCall
import FlowTemporalFutureSegment

/-!
Bridge a text-specific for-of loop with the value-array cursor. The
whole trial sequence is applied to each value read from that array.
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


variable {act : TemporalInfinity.Step S Text}

def onText (action : TemporalInfinity.Step S Text) (v : V) (w t : World S) :=
  ∃ x, v = text x ∧ action x w t

theorem lifted (h : Walk act i n w k xs t) :
    TemporalTypes.Walk (onText act) i n w k (xs.map text) t := by
  induction h with
  | done len => exact .done len
  | next len lt read step _ ih => exact .more len lt read ⟨_,rfl,step⟩ ih

theorem lowered (h : TemporalTypes.Walk (onText act) i n w k (xs.map text) t) :
    Walk act i n w k xs t := by
  induction xs generalizing w k with
  | nil =>
    cases h with | done len => exact .done len
  | cons x xs ih =>
    cases h with
    | more len lt read step rest =>
      obtain ⟨y,eq,body⟩ := step
      cases eq
      exact .next len lt read body (ih rest)

def body (strict : Bool) (global : Object) (env : CalendarId.Host) (r : Realm)
    (p : TemporalFuture.Program) (i : ObjectId) : V → Code S Unit
  | .primitive (.text s) => series strict global env r p i s p.trials
  | _ => .blocked "calendar array contained a non-string value"

theorem body_iff {value : V} : Runs sys (body strict global env r p i value) w () t ↔
    onText (Body strict env r p i) value w t := by
  constructor
  · intro run
    unfold body at run
    split at run
    · exact ⟨_,rfl,series_iff.mp run⟩
    · cases run
  · rintro ⟨_,rfl,step⟩
    exact series_iff.mpr step

def calendarLoop (strict : Bool) (global : Object) (env : CalendarId.Host) (r : Realm)
    (p : TemporalFuture.Program) (i j n k : Nat) (xs : List Text) : Code S Unit :=
  walk (body strict global env r p i) j n k (xs.map text)

theorem loop_iff : Runs sys (calendarLoop strict global env r p i j n k xs) w () t ↔
    Walk (Body strict env r p i) j n w k xs t :=
  (walk_iff fun _ _ => body_iff).trans ⟨lowered,lifted⟩

theorem loop_append {ys : List Text} :
    Trace (calendarLoop strict global env r p i j n k (xs ++ ys)) w () t ↔
      ∃ u, Trace (segment (body strict global env r p i) j n k (xs.map text)) w () u ∧
        Trace (calendarLoop strict global env r p i j n (k+xs.length) ys) u () t := by
  rw [calendarLoop,List.map_append,walk_append,List.length_map]
  rfl

end JsProof.Test262.TemporalFutureComposition
