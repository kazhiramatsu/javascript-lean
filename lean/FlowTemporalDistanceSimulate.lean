import FlowTemporalDistancePrepare
import FlowTemporalDistanceRun

/-!
Lockstep execution from the initial lexical environment. The
deterministic function threads the world and calendars obtained from
each completed operation through every subsequent one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistanceComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalDistance (Action)
variable {xs ys : List Action} {x : Call}

open TemporalMove (Scope)
open TemporalDay (Extension)
open TemporalDistance (outer Live)
variable {start stop : Store} {y : Action}

def advance (strict : Bool) (r : Host) (c : Context) (start : Store)
    (e : Env) (w : World S) (a : Calendars) : Action → Option (Image S)
  | .plain item => plain r c start e w a item
  | .assertion x => do
    let (t,b) ← perform strict r c e x start w a
    return (e,t,b)

theorem advance_exact (strict : Bool) (domain : allowed y)
    (live : Live r c.p w) (ready : TemporalMove.State r.prior c start e w a)
    (scope : Scope start e (outer (y :: xs)))
    (step : TemporalDistance.update c start y = some stop) :
    ∃ f t b, advance strict r c start e w a y = some (f,t,b) ∧
      Pass (action strict r c e f y) w a t b ∧ Extension w a t b ∧
      Scope stop f (outer xs) ∧ TemporalMove.State r.prior c stop f t b := by
  cases y with
  | plain item => exact plain_exact (s:=item) strict domain ready scope step
  | assertion x =>
    rw [TemporalDistance.update] at step
    obtain ⟨d,comp,step⟩ := Shift.unpack step
    cases step
    obtain ⟨t,b,made,ran,keep⟩ := perform_exact strict live ready comp
    exact ⟨e,t,b,Assign.bind_some_iff.mpr ⟨_,made,rfl⟩,
      after_iff.mpr ⟨choose_iff.mpr ⟨d,ran⟩,rfl⟩,
      keep,scope,(ready.extend keep).locals rfl (fun h => h)⟩

def replay (strict : Bool) (r : Host) (c : Context) :
    Store → Env → World S → Calendars → List Action → Option (Image S)
  | _,e,w,a,[] => some (e,w,a)
  | start,e,w,a,y::ys => do
    let mid ← TemporalDistance.update c start y
    let (g,u,l) ← advance strict r c start e w a y
    replay strict r c mid g u l ys

theorem replay_exact (strict : Bool) (ok : xs.all allowed)
    (live : Live r c.p w) (ready : TemporalMove.State r.prior c start e w a)
    (scope : Scope start e (outer xs)) (trace : Segment c start xs stop) :
    ∃ f t b, replay strict r c start e w a xs = some (f,t,b) ∧
      Pass (steps strict r c e xs f) w a t b ∧ Extension w a t b ∧
      TemporalMove.State r.prior c stop f t b := by
  induction xs generalizing start e w a with
  | nil =>
    have same := segment_iff.mp trace
    cases same
    exact ⟨e,w,a,rfl,check_iff.mpr ⟨rfl,rfl,rfl⟩,
      TemporalDay.same (World.unchanged _) _,ready⟩
  | cons y ys ih =>
    obtain ⟨domain,all⟩ := Bool.and_eq_true_iff.mp ok
    rw [Segment,TemporalPlans.trace_iff,Flow.Series.cons] at trace
    obtain ⟨mid,head,tail⟩ := trace
    have one : TemporalDistance.update c start y = some mid := symbolic_ok.mp head
    obtain ⟨g,u,l,made,ran,keep,more,post⟩ := advance_exact strict domain live ready scope one
    obtain ⟨f,t,b,done,rest,held,last⟩ :=
      ih all (live.keep keep.kept) post more (TemporalPlans.trace_iff.mpr tail)
    refine ⟨f,t,b,?_,choose_iff.mpr ⟨g,seq_iff.mpr ⟨u,l,ran,rest⟩⟩,keep.trans held,last⟩
    rw [replay]
    exact Assign.bind_some_iff.mpr ⟨_,one,Assign.bind_some_iff.mpr ⟨_,made,done⟩⟩

end JsProof.Test262.TemporalDistanceComposition
