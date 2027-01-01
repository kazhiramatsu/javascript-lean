import FlowTemporalChainBuild

/-!
When a second year is present, run another row with exactly the
heap, globals and calendar table left by the first year. Presence of
both a field set and its reference is required for that execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open TemporalChain (Remaining names scope Vars Stored)
open TemporalDay (Extension)
open TemporalMerge (Live)

def remaining (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (xs : List Assertion)
    (e : Env) : Option Fields → Option ObjectId → Env → Plan S
  | none,none,g => check fun _ _ => g = e
  | some fields,some h,g => row strict r p xs "year1" h fields e g
  | _,_,_ => abort

theorem remaining_iff :
    Pass (remaining strict r p xs e other extra g) w a t b ↔
      Remaining strict r p xs e w a other extra g t b := by
  constructor
  · intro ok
    cases other <;> cases extra
    · obtain ⟨rfl,rfl,rfl⟩ := check_iff.mp ok
      exact .done
    · exact False.elim (abort_iff.mp ok)
    · exact False.elim (abort_iff.mp ok)
    · exact .last (row_iff.mp ok)
  · intro h
    cases h with
    | done => exact check_iff.mpr ⟨rfl,rfl,rfl⟩
    | last ran => exact row_iff.mpr ran

def remainingImage (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (xs : List Assertion)
    (e : Env) (other : Option Fields) (extra : Option ObjectId) (w : World S) (a : Calendars) :
    Option (Env × World S × Calendars) :=
  match other,extra with
  | none,none => some (e,w,a)
  | some fields,some h => rowImage strict r p xs "year1" h fields e w a
  | _,_ => none

theorem remaining_image (ok : Pass (remaining strict r p xs e other extra g) w a t b) :
    remainingImage strict r p xs e other extra w a = some (g,t,b) := by
  cases remaining_iff.mp ok with
  | done => rfl
  | last ran => exact row_image (row_iff.mpr ran)

theorem remaining_exact (strict : Bool) (i : ObjectId) (a : Calendars)
    (live : Live r p w) (stored : Stored r p w other extra)
    (vars : Vars (names xs) e) (loc : e.locals = (scope p i).locals)
    (ok : TemporalChain.lastOk p xs other = true) :
    ∃ g t b, Pass (remaining strict r p xs e other extra g) w a t b ∧
      Vars (names xs) g ∧ g.locals = e.locals ∧ Extension w a t b := by
  cases stored with
  | none =>
    exact ⟨e,w,a,check_iff.mpr ⟨rfl,rfl,rfl⟩,vars,rfl,TemporalDay.same (World.unchanged _) _⟩
  | some bag => exact row_exact strict "year1" i a live bag vars loc ok

end JsProof.Test262.TemporalChainComposition
