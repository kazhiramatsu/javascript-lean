import Test262TemporalWrapPrepare

/-!
The helper observes the exact expected duration. The inverse application
of its date fields must reach the second date even at month ends. Each
assertion starts in the heap and slot map left by the previous one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrap
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalDistance (Invoked invoked Returns compute)
open TemporalMove (Receiver)
open TemporalBoundary (each)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j : ObjectId} {d : Amount} {strict opt : Bool} {q : Block}

variable {label : Text} {x : Assertion} {xs : List Assertion}

theorem exactDuration (step : Invoked strict r c e w a (x.call label) d t b) : x.expected = d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := step
  exact TemporalMatrix.exactAmount h

theorem recovers (step : Invoked strict r c e w a (x.call label) x.expected t b) :
    ∃ i v u h j z m s,
      Receiver strict r.prior c e w a i v u h x.first ∧
      Receiver strict r.prior c e u h j z m s x.second ∧
      Returns r c i j v z m s (x.call label) x.expected t b ∧
      Shift.Applied c.p.system c.p.kind v x.expected c.sub false (.normal z) := by
  obtain ⟨i,v,u,h,j,z,m,s,p,_,_,_,_,q,out⟩ := step
  exact ⟨i,v,u,h,j,z,m,s,p,q,out,out.recovers⟩

inductive Calls (strict : Bool) (r : Host) (c : Context) (e : Env) (label : Text) :
    List Assertion → World S → Calendars → World S → Calendars → Prop where
  | done {w : World S} {a : Calendars} : Calls strict r c e label [] w a w a
  | next {x : Assertion} {xs : List Assertion} {w u t : World S} {a l b : Calendars} :
      Invoked strict r c e w a (x.call label) x.expected u l →
      Calls strict r c e label xs u l t b →
      Calls strict r c e label (x::xs) w a t b

theorem callAll (strict : Bool) (live : Live r c.p w) (s : State r.prior c st e w a)
    (ok : tests c st xs label) :
    ∃ t b, Calls strict r c e label xs w a t b ∧ Extension w a t b := by
  unfold tests at ok
  induction xs generalizing w a with
  | nil => exact ⟨_,_,.done,same (World.unchanged _) _⟩
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases eq : compute c st (x.call label) with
    | none => rw [eq] at head;contradiction
    | some d =>
      obtain ⟨u,l,step,ex⟩ := invoked strict live s eq
      have correct := exactDuration step
      subst d
      obtain ⟨t,b,steps,finish⟩ := ih (live.keep ex.kept) (s.extend ex) tail
      exact ⟨t,b,.next step steps,ex.trans finish⟩

end JsProof.Test262.TemporalWrap
