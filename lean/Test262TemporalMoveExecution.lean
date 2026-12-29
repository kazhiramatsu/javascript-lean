import Test262TemporalMoveStep
import Test262TemporalBoundary

/-!
An accepted sequence can execute from any conforming realm, arbitrary
existing calendar storage, and a Script target with room for its one
optional var declaration. The final state retains all initialized slots.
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
open TemporalBuiltin (Target listed)
variable {strict : Bool} {xs : List Statement} {last : Store}

inductive Executes (strict : Bool) (r : Host) (c : Context) :
    Env → World S → Calendars → List Statement → Env → World S → Calendars → Prop where
  | done {env : Env} {start : World S} {store : Calendars} :
      Executes strict r c env start store [] env start store
  | next {env mid stop : Env} {start after finish : World S} {before store later : Calendars}
      {item : Statement} {rest : List Statement}
      (step : Effect strict r c env start before mid after store item)
      (tail : Executes strict r c mid after store rest stop finish later) :
      Executes strict r c env start before (item::rest) stop finish later

theorem execute (strict : Bool) (s : State r c st e w a) (sc : Scope st e xs)
    (ok : run c st xs = some last) :
    ∃ f t b, Executes strict r c e w a xs f t b ∧ Extension w a t b ∧ State r c last f t b := by
  induction xs generalizing st e w a with
  | nil =>
    cases ok
    exact ⟨e,w,a,.done,same (World.unchanged _) _,s⟩
  | cons x xs ih =>
    rw [run] at ok
    obtain ⟨next,one,later⟩ := Shift.unpack ok
    obtain ⟨f,t,b,step,ex,more,post⟩ := progress strict s sc one
    obtain ⟨z,u,h,rest,keep,final⟩ := ih post more later
    exact ⟨z,u,h,.next step rest,ex.trans keep,final⟩

def Allowed (xs : List Statement) (target : Object) :=
  hoist xs → target.extensible = true ∧ target.own scratch = none

def Realized (strict : Bool) (c : Context) (xs : List Statement) (r : Host)
    (w : World S) (store : Calendars) (target : Object) :=
  ∃ e f t b last, Prepared strict xs target e ∧ Executes strict r c e w store xs f t b ∧
    Extension w store t b ∧ State r c last f t b ∧ last.tested = true ∧ run c {} xs = some last

structure Verified (strict : Bool) (c : Context) (xs : List Statement) : Prop where
  duration : (Target.ctor "Duration").Listed
  fromDate : c.p.factory.Listed
  method : (TemporalBoundary.target c.p c.sub).Listed
  concrete : Realized strict c xs TemporalBoundary.Example.realm
    (TemporalBoundary.Example.world c.p) (fun _ => none) {}
  execute : ∀ (S : Type) (r : Host) (w : World S) (store : Calendars) (target : Object),
    Live r c.p w → Allowed xs target → Realized strict c xs r w store target

theorem realized (strict : Bool) (ok : verify c xs) (live : Live r c.p w) (a : Calendars)
    (target : Object) (can : Allowed xs target) : Realized strict c xs r w a target := by
  obtain ⟨sep,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,decl,sc⟩ := setup strict target sep can
  have start : State r c {} e w a :=
    ⟨live,by intro q y h; cases h⟩
  split at hit
  · next last work =>
    obtain ⟨f,t,b,steps,ex,post⟩ := execute strict start sc work
    exact ⟨e,f,t,b,last,decl,steps,ex,post,hit,work⟩
  · contradiction

theorem verified (strict : Bool) (ok : verify c xs) : Verified strict c xs :=
  ⟨listed rfl,listed (TemporalMerge.known c.p.kind).1,TemporalBoundary.method _ _,
    realized strict ok (TemporalBoundary.Example.live _) _ _ (fun _ => ⟨rfl,rfl⟩),
    fun _ _ _ a target live can => realized strict ok live a target can⟩

end JsProof.Test262.TemporalMove
