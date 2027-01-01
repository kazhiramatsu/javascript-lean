import FlowTemporalMoveSeparation

/-!
A statement can allocate objects or mutate the global scratch binding
without changing the abstract date value. Require the exact value
computed by each operand plan to appear in the concrete creation,
call or helper observation at that same transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMoveComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Expected Calendars)
open TemporalBoundary (Host Live Start)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove TemporalPlans
open Flow (Runs)


variable {S : Type} {r : Host} {c : TemporalMove.Context} {strict : Bool}
  {sys : Machine TemporalMove.Store} {st mid last : TemporalMove.Store}
  {xs ys : List TemporalMove.Statement} {head : TemporalMove.Statement}
  {x : Start} {amt : Amount} {call : TemporalMove.Call} {out : Answer} {m : Mode}
  {v : DateValue} {src first second : Key} {k : Key} {exp : Expected}
variable {pendingRows : List TemporalMove.Statement} {e f : Env}
  {w t : World S} {a b : Calendars} {target : Object}

open TemporalMerge (Observed At)
open TemporalDay (Initialized)

def Matches (strict : Bool) (r : Host) (c : TemporalMove.Context)
    (st : TemporalMove.Store) (e : Env) (w : World S) (a : Calendars)
    (f : Env) (t : World S) (b : Calendars) : TemporalMove.Statement → Prop
  | .date k x => ∃ i v,
      Trace (makeDate c x) st v st ∧ Made strict r c e x w a i v t b ∧
      Initialized (.script strict) e k (.object i) f
  | .inspect src expected => ∃ i v,
      Trace (receiver c src) st v st ∧ Receiver strict r c e w a i v t b src ∧
      Shift.Valid c.p.system c.p.kind v ∧ At r.host c.p v t b i ∧ Observed expected c.p v
  | .normal call expected => ∃ v,
      Trace (calculate c call) st (.normal v) st ∧
      Invoked strict r c e w a call (.normal v) t b ∧ Observed expected c.p v
  | .rejected call => Trace (calculate c call) st .rangeError st ∧
      Invoked strict r c e w a call .rangeError t b
  | .roundTrip mode src first second expected => ∃ i v,
      Trace (around c src first second) st v st ∧
      Twice strict r c e w a src first second i v t b ∧ ResultBinding strict e i f mode ∧
      Observed expected c.p v
  | .calendar | .options | .duration .. => True

def Advances (strict : Bool) (r : Host) (c : TemporalMove.Context)
    (st : TemporalMove.Store) (e : Env) (w : World S) (a : Calendars)
    (head : TemporalMove.Statement) (xs : List TemporalMove.Statement) (last : TemporalMove.Store) :=
  ∃ f t b, Effect strict r c e w a f t b head ∧ Matches strict r c st e w a f t b head ∧
    Extension w a t b ∧ Scope last f xs ∧ State r c last f t b

open Civil.Shift (unpack requireTrue)

theorem advances (strict : Bool) (pre : State r c st e w a)
    (scope : Scope st e (head::xs)) (stepRun : Trace (step c head) st () last) :
    Advances strict r c st e w a head xs last := by
  have ok := step_trace.mp stepRun
  cases head with
  | calendar | options | duration =>
    obtain ⟨_,_,_,action,ex,sc,post⟩ := progress strict pre scope ok
    exact ⟨_,_,_,action,True.intro,ex,sc,post⟩
  | date k x =>
    rw [update] at ok
    obtain ⟨v,built,ok⟩ := unpack ok
    cases ok
    obtain ⟨i,t,b,build,valid,atI,ex⟩ := made strict pre built
    obtain ⟨f,start,more,post⟩ := TemporalMove.bind (k := k) (item := .date v)
      (arg := .object i) strict scope (pre.extend ex) rfl rfl ⟨valid,atI⟩
    have computed : Trace (makeDate c x) st v st := trace_iff.mpr (make_ok.mpr ⟨built,rfl⟩)
    exact ⟨f,t,b,⟨i,v,build,start⟩,⟨i,v,computed,build,start⟩,ex,more,post⟩
  | inspect src exp =>
    rw [update] at ok
    obtain ⟨v,built,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    obtain ⟨i,t,b,observed,valid,atI,ex⟩ := TemporalMove.receiver (op := src) strict pre built
    have view := TemporalBoundary.observed (e := exp) (p := c.p) valid (requireTrue eq)
    have computed : Trace (receiver c src) st v st := trace_iff.mpr (receiver_ok.mpr ⟨built,rfl⟩)
    exact ⟨e,t,b,⟨rfl,i,v,observed,valid,atI,view⟩,⟨i,v,computed,observed,valid,atI,view⟩,
      ex,scope,(pre.extend ex).locals rfl (fun h => h)⟩
  | normal call exp =>
    rw [update] at ok
    obtain ⟨answer,ans,ok⟩ := unpack ok
    cases answer with
    | rangeError => contradiction
    | normal v =>
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases ok
      obtain ⟨t,b,called,ex⟩ := invoked strict pre ans
      have view := TemporalBoundary.observed (e := exp) (p := c.p) called.valid (requireTrue eq)
      exact ⟨e,t,b,⟨rfl,v,called,view⟩,⟨v,calculate_trace.mpr ⟨ans,rfl⟩,called,view⟩,
        ex,scope,(pre.extend ex).locals rfl (fun h => h)⟩
  | rejected call =>
    obtain ⟨run,eq⟩ := rejection_iff.mp stepRun
    subst last
    obtain ⟨t,b,called,ex⟩ := invoked strict pre (calculate_trace.mp run).1
    exact ⟨e,t,b,⟨rfl,called.rejected,called⟩,⟨run,called⟩,
      ex,scope,(pre.extend ex).locals rfl (fun h => h)⟩
  | roundTrip m src first second exp =>
    rw [update] at ok
    obtain ⟨y,modeOK,ok⟩ := unpack ok
    obtain ⟨v,work,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    obtain ⟨i,t,b,called,valid,ex⟩ := chained strict pre work
    obtain ⟨f,assigned,more,post⟩ := assign strict scope (pre.extend ex) i modeOK
    have view := TemporalBoundary.observed (e := exp) (p := c.p) valid (requireTrue eq)
    exact ⟨f,t,b,⟨i,v,called,assigned,view⟩,
      ⟨i,v,around_trace.mpr ⟨work,rfl⟩,called,assigned,view⟩,ex,more,post⟩

end JsProof.Test262.TemporalMoveComposition
