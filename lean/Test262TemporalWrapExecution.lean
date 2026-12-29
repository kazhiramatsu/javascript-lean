import Test262TemporalWrapLoop

/-!
At block exit the next block receives the original outer environment,
the resulting heap, and all slots accumulated by the previous calls.
The body cannot disappear by choosing an empty iteration domain.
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


open TemporalMatrix (available)
open TemporalBoundary (each)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j : ObjectId} {d : Amount} {strict opt : Bool} {q : Block}

variable {qs : List Block}

def Completed (strict : Bool) (r : Host) (c : Context) (e : Env)
    (q : Block) (w : World S) (a : Calendars) (t : World S) (b : Calendars) :=
  ∃ f u l, Declared strict r c e w a q f u l ∧ q.assertions.isEmpty = false ∧
    (∀ x ∈ q.assertions, x.unit.isNone = q.loop) ∧
    if q.loop then Repeated strict r c f q.assertions u l t b
    else Calls strict r c f [] q.assertions u l t b

theorem complete (strict : Bool) (ready : Ready r c.p w) (s : State r.prior c (initial opt) e w a)
    (root : Outer e) (ok : q.check c opt) :
    ∃ t b, Completed strict r c e q w a t b ∧ Extension w a t b := by
  obtain ⟨fresh,ne,uses,st,work,tests⟩ := compiled ok
  obtain ⟨f,u,l,dates,ex,post,room⟩ := enter strict s root fresh work
  have more := ready.keep ex.kept
  cases loop : q.loop with
  | false =>
    have single : [] ∈ labels q.loop := by rw [loop];exact List.mem_cons_self
    obtain ⟨t,b,steps,done⟩ := callAll strict more.live post (tests [] single)
    refine ⟨t,b,⟨f,u,l,dates,ne,uses,?_⟩,ex.trans done⟩
    rw [loop];exact steps
  | true =>
    have flags := fun x h => (uses x h).trans loop
    rw [loop] at tests
    obtain ⟨t,b,steps,done⟩ := repeated strict more post room flags tests
    refine ⟨t,b,⟨f,u,l,dates,ne,uses,?_⟩,ex.trans done⟩
    rw [loop];exact steps

inductive Runs (strict : Bool) (r : Host) (c : Context) (e : Env) :
    List Block → World S → Calendars → World S → Calendars → Prop where
  | done {w : World S} {a : Calendars} : Runs strict r c e [] w a w a
  | next {q : Block} {qs : List Block} {w u t : World S} {a l b : Calendars} :
      Completed strict r c e q w a u l → Runs strict r c e qs u l t b →
      Runs strict r c e (q::qs) w a t b

theorem runAll (strict : Bool) (ready : Ready r c.p w) (s : State r.prior c (initial opt) e w a)
    (root : Outer e) (ok : qs.all (Block.check c opt)) :
    ∃ t b, Runs strict r c e qs w a t b ∧ Extension w a t b := by
  induction qs generalizing w a with
  | nil => exact ⟨_,_,.done,same (World.unchanged _) _⟩
  | cons q qs ih =>
    rw [List.all_cons] at ok
    obtain ⟨h,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,l,step,ex⟩ := complete strict ready s root h
    obtain ⟨t,b,rest,post⟩ := ih (ready.keep ex.kept) (s.extend ex) tail
    exact ⟨t,b,.next step rest,ex.trans post⟩

end JsProof.Test262.TemporalWrap
