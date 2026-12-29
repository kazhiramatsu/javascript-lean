import Test262TemporalMoveCall

/-!
A chained expression performs a fresh lookup on its intermediate
result. The second duration is read after this first allocation.
No cancellation law is assumed for month-end arithmetic.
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
open TemporalBoundary (Invoke invoke)
open Shift (unpack)
variable {strict : Bool} {src first second : Key}

def Twice (strict : Bool) (r : Host) (c : Context) (e : Env) (w : World S) (a : Calendars)
    (src first second : Key) (j : ObjectId) (z : DateValue) (t : World S) (b : Calendars) :=
  ∃ id v i d mid y u m q f,
    e.read (.script strict) src = some (.object id) ∧
    e.read (.script strict) first = some (.object i) ∧
    Invoke r c.p c.sub id v (.span i d false) w a mid y u m ∧
    e.read (.script strict) second = some (.object q) ∧
    Invoke r c.p c.sub mid y (.span q f false) u m j z t b

theorem chained (strict : Bool) (s : State r c st e w a)
    (ok : twice c st src first second = some z) :
    ∃ j t b, Twice strict r c e w a src first second j z t b ∧
      Shift.Valid c.p.system c.p.kind z ∧ Extension w a t b := by
  unfold twice at ok
  obtain ⟨v,fromDate,ok⟩ := unpack ok
  obtain ⟨d,one,ok⟩ := unpack ok
  obtain ⟨answer,tick,ok⟩ := unpack ok
  cases answer with
  | rangeError => contradiction
  | normal y =>
    obtain ⟨id,ref,valid,atI⟩ := s.priorDate fromDate
    obtain ⟨i,dref,span⟩ := s.priorDuration one
    have step := Shift.applied valid tick
    obtain ⟨mid,u,m,hit⟩ := invoke (src := .span i d false) s.live atI span step
    have later := s.extend hit.preserved
    obtain ⟨f,two,ok⟩ := unpack ok
    obtain ⟨q,ref2,span2⟩ := later.priorDuration two
    obtain ⟨ans,tock,ok⟩ := unpack ok
    cases ans with
    | rangeError => contradiction
    | normal result =>
      cases ok
      have step2 := Shift.applied step.kept tock
      obtain ⟨j,t,b,hit2⟩ := invoke (src := .span q f false) later.live hit.slot span2 step2
      exact ⟨j,t,b,⟨id,v,i,d,mid,y,u,m,q,f,(ref.read _).1,(dref.read _).1,
        hit,(ref2.read _).1,hit2⟩,step2.kept,hit.preserved.trans hit2.preserved⟩

end JsProof.Test262.TemporalMove
