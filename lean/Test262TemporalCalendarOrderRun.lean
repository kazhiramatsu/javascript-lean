import Test262TemporalCalendarOrderProgram

/-!
Execute declarations, unanchored calls and anchored calls in source order, carrying each newly created object and retaining the reference through the last comparison.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration)
open TemporalRound (Point Held Created)
open TemporalDurationOrder (Names Agrees Expect find realmKey)
open TemporalPrecision (Bag Seen)
open CalendarOrder (compareAt Compared)
open GeneratorMeta (V key ascii unpack)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {day : Date} {x : String} {s : Text}
variable {bound : Option Date} {varId : Option ObjectId}
  {ref : Reference} {table : Names Duration} {env : Names ObjectId}

inductive Runs (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) :
    Names ObjectId → Option ObjectId → List Step → World S → World S → Prop where
  | bind {env id arg rest} {i : ObjectId} {ref : Option ObjectId} {w t z : World S} :
      find id env = none → TemporalRelativeReject.Constructed strict r w arg i t →
      Runs strict r e fn ((id,i)::env) ref rest t z →
      Runs strict r e fn env ref (.bind id arg :: rest) w z
  | anchor {env src rest} {p : Date} {i : ObjectId} {w t z : World S} :
      Built strict r w src p i t → Runs strict r e fn env (some i) rest t z →
      Runs strict r e fn env none (.anchor src :: rest) w z
  | next {env c rest} {ref : Option ObjectId} {w t z : World S} :
      Observed strict r e fn env ref w t c → Runs strict r e fn env ref rest t z →
      Runs strict r e fn env ref (.check c :: rest) w z
  | last {env c} {ref : Option ObjectId} {w z : World S} :
      Observed strict r e fn env ref w z c → Runs strict r e fn env ref [.check c] w z

theorem runs {body : List Step} (strict : Bool) (h : Ready r e fn w)
    (agree : Agrees r w table env) (set : Available r w bound varId)
    (ok : steps table bound body = true) :
    ∃ z, Runs strict r e fn env varId body w z ∧ w.extendsHeap z := by
  induction body generalizing env table bound varId w with
  | nil => cases ok
  | cons row rest ih =>
    cases row with
    | bind id arg =>
      rw [steps,Bool.and_eq_true] at ok
      obtain ⟨fresh,control⟩ := ok
      obtain ⟨d,argOK,checked⟩ := selectSome control
      obtain ⟨i,t,made,held,wt⟩ := TemporalRelativeType.construct strict h.base argOK
      have more := (agree.keep wt).bind id held.held held.valid
      obtain ⟨z,after,tz⟩ := ih (h.keep wt) more (set.more wt) checked
      have clear : find id table = none := by
        cases hit : find id table <;> first | rfl | rw [hit] at fresh; cases fresh
      exact ⟨_,.bind (agree.empty _ clear) made after,World.append wt tz⟩
    | anchor src =>
      rw [steps,Bool.and_eq_true] at ok
      obtain ⟨empty,control⟩ := ok
      cases bound with
      | some => cases empty
      | none =>
        cases varId with
        | some => cases set
        | none =>
          obtain ⟨p,dateOK,checked⟩ := selectSome control
          obtain ⟨i,t,built,wt⟩ := build strict h dateOK
          obtain ⟨z,after,tz⟩ := ih (bound := some p) (varId := some i) (h.keep wt)
            (agree.keep wt) built.held checked
          exact ⟨_,.anchor built after,World.append wt tz⟩
    | check q =>
      rw [steps,Bool.and_eq_true] at ok
      obtain ⟨t,event,wt⟩ := observe strict h agree set ok.1
      cases rest with
      | nil => exact ⟨t,.last event,wt⟩
      | cons r rs =>
        obtain ⟨z,after,tz⟩ := ih (h.keep wt) (agree.keep wt) (set.more wt) ok.2
        exact ⟨_,.next event after,World.append wt tz⟩

def Executed (strict : Bool) (p : Program) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (w z : World S) := Runs strict r e fn [] none p.body w z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (w : World S),
    Ready r e fn w → ∃ z, Executed strict p r e fn w z

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r e fn w h
  exact runs (bound := none) strict h (TemporalDurationOrder.start _ _) trivial ok

end JsProof.Test262.TemporalCalendarOrder
