import Test262TemporalMoveEval

/-!
Each initialized name has an immutable lexical cell in the Script
environment. Values carry their heap brands, including the calendar's
date slots and the duration's original argument components.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMove
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Expected Calendars At OptionAt)
open TemporalBoundary (Host Live Start Span)
open TemporalDay (Extension same grow)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)

open TopLevel (Env Goal)
open TemporalDay (bound Pending Initialized)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u : World S}
  {a b h : Calendars} {x : Start} {d : Amount} {i j : ObjectId} {v z : DateValue}
  {k : Key} {g : Goal} {arg : V} {item : Item}

def Represents (r : Host) (c : Context) (w : World S) (a : Calendars) : Item → V → Prop
  | .calendar,y => y = str c.p.system.name
  | .options,.object id => OptionAt r.base w id
  | .date val,.object id => Shift.Valid c.p.system c.p.kind val ∧ At r.host c.p val w a id
  | .duration amt,.object id => Span r amt w id
  | _,_ => False

structure State (r : Host) (c : Context) (st : Store) (e : Env) (w : World S) (a : Calendars) : Prop where
  live : Live r c.p w
  prior : ∀ {k y}, seek k st.refs = some y → ∃ z, bound e k z ∧ Represents r c w a y z

theorem Represents.keep (value : Represents r c w a item arg) (ex : Extension w a t b) :
    Represents r c t b item arg := by
  cases item with
  | calendar => exact value
  | options =>
    cases arg with
    | object => exact OptionAt.keep value ex.kept
    | _ => exact False.elim value
  | date =>
    cases arg with
    | object => exact ⟨value.1,ex.slots value.2⟩
    | _ => exact False.elim value
  | duration =>
    cases arg with
    | object => exact Span.keep value ex.kept
    | _ => exact False.elim value

theorem State.extend (s : State r c st e w a) (ex : Extension w a t b) :
    State r c st e t b := by
  refine ⟨s.live.keep ex.kept,?_⟩
  intro id y hy
  obtain ⟨z,hz,hv⟩ := s.prior hy
  exact ⟨z,hz,hv.keep ex⟩

theorem State.add (s : State r c st e w a) (init : Initialized g e k arg f)
    (rep : Represents r c w a item arg) : State r c (st.insert k item) f w a := by
  refine ⟨s.live,?_⟩
  intro q y hit
  change seek q ((k,item)::st.refs) = some y at hit
  rw [seek] at hit
  split at hit
  · next eq =>
    cases hit
    subst q
    exact ⟨_,init.now,rep⟩
  · obtain ⟨z,hz,hv⟩ := s.prior hit
    exact ⟨z,init.keeps hz,hv⟩

theorem State.priorDate (s : State r c st e w a) (ok : storedDate st k = some v) :
    ∃ i, bound e k (.object i) ∧ Shift.Valid c.p.system c.p.kind v ∧ At r.host c.p v w a i := by
  rw [storedDate] at ok
  cases hit : seek k st.refs with
  | none => rw [hit] at ok;contradiction
  | some x =>
    rw [hit] at ok
    cases x with
    | date =>
      cases ok
      obtain ⟨z,read,rep⟩ := s.prior hit
      cases z with
      | object => exact ⟨_,read,rep⟩
      | _ => exact False.elim rep
    | _ => contradiction

theorem State.priorDuration (s : State r c st e w a) (ok : storedDuration st k = some d) :
    ∃ i, bound e k (.object i) ∧ Span r d w i := by
  rw [storedDuration] at ok
  cases hit : seek k st.refs with
  | none => rw [hit] at ok;contradiction
  | some x =>
    rw [hit] at ok
    cases x with
    | duration =>
      cases ok
      obtain ⟨z,read,rep⟩ := s.prior hit
      cases z with
      | object => exact ⟨_,read,rep⟩
      | _ => exact False.elim rep
    | _ => contradiction

theorem State.policy (s : State r c st e w a) (ok : ready st true) :
    ∃ i, bound e TemporalMove.policy (.object i) ∧ OptionAt r.base w i := by
  rw [ready] at ok
  cases hit : seek TemporalMove.policy st.refs with
  | none => rw [hit] at ok;contradiction
  | some x =>
    rw [hit] at ok
    cases x with
    | options =>
      obtain ⟨z,read,rep⟩ := s.prior hit
      cases z with
      | object => exact ⟨_,read,rep⟩
      | _ => exact False.elim rep
    | _ => contradiction

end JsProof.Test262.TemporalMove
