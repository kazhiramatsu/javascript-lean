import Test262TemporalDurationOrderCall

/-!
Interleave declarations with calls. Neither lookup in an uninitialized binding nor a second declaration of the same name is admitted. The execution tracks all allocations through numeric and exceptional completions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeReject (Action Method)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration Context)
open TemporalRound (Held Created)
open DurationOrder (resolve Computes)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {x : String}

variable {table : Names Duration} {env : Names ObjectId}

inductive Runs (strict : Bool) (r : Realm) (e : TypeErrorInfo) :
    Names ObjectId → List Line → World S → World S → Prop where
  | declare {env id arg rest} {i : ObjectId} {w t z : World S} :
      find id env = none → TemporalRelativeReject.Constructed strict r w arg i t →
      Runs strict r e ((id,i)::env) rest t z →
      Runs strict r e env (.decl id arg :: rest) w z
  | next {env c rest} {w t z : World S} :
      Performed strict r e env c w t → Runs strict r e env rest t z →
      Runs strict r e env (.assert c :: rest) w z
  | last {env c} {w z : World S} : Performed strict r e env c w z →
      Runs strict r e env [.assert c] w z

theorem runs {body : List Line} (strict : Bool) (home : Scope r e fn realmKey w)
    (agree : Agrees r w table env) (ok : steps table body = true) :
    ∃ z, Runs strict r e env body w z ∧ w.extendsHeap z := by
  induction body generalizing env table w with
  | nil => cases ok
  | cons row rest ih =>
    cases row with
    | decl id arg =>
      rw [steps,Bool.and_eq_true] at ok
      obtain ⟨fresh,control⟩ := ok
      cases eq : duration arg with
      | none => rw [eq] at control; cases control
      | some d =>
        rw [eq] at control
        obtain ⟨i,t,made,h,wt⟩ := TemporalRelativeType.construct strict home eq
        have more := (agree.keep wt).bind id h.held h.valid
        obtain ⟨z,after,tz⟩ := ih h.scope more control
        have clear : find id table = none := by
          cases hit : find id table <;> first | rfl | rw [hit] at fresh; cases fresh
        exact ⟨_,.declare (agree.empty _ clear) made after,World.append wt tz⟩
    | assert c =>
      rw [steps,Bool.and_eq_true] at ok
      obtain ⟨t,event,wt⟩ := perform strict home agree ok.1
      cases rest with
      | nil => exact ⟨t,.last event,wt⟩
      | cons r rs =>
        obtain ⟨z,after,tz⟩ := ih (home.keep wt) (agree.keep wt) ok.2
        exact ⟨_,.next event after,World.append wt tz⟩

def Executed (strict : Bool) (p : Program) (r : Realm) (e : TypeErrorInfo)
    (w z : World S) := Runs strict r e [] p.body w z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (w : World S),
    Scope r e fn realmKey w → ∃ z, Executed strict p r e w z

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r e fn w h
  exact runs strict h (start _ _) ok

end JsProof.Test262.TemporalDurationOrder
