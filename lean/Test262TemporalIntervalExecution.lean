import Test262TemporalIntervalResult

/-!
Thread the environment, heap and calendar map through all declarations, method calls, result writes and assertions. Include an explicit instance of the live-realm conditions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInterval
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span Start)
open TemporalDay (Extension same grow Initialized bound Pending)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove (Context Store State storedDate Operand)
open TemporalDistance (Call method compute Host Live)
open TemporalLex (Tokens take string)
open TemporalChain (Global Write)
variable {S : Type} {r : Host} {c : Context} {st last : Store} {e f : Env}
  {w t u : World S} {a b : Calendars} {x : Binding} {xs : List Action}
  {i j : ObjectId} {v : DateValue} {k : Key} {strict : Bool} {d : Amount}
  {call : Call} {mode : Save}

open TemporalDistance (invoked)

inductive Executes (strict : Bool) (r : Host) (c : Context) :
    Env → World S → Calendars → List Action → Env → World S → Calendars → Prop where
  | done {env : Env} {start : World S} {store : Calendars} :
      Executes strict r c env start store [] env start store
  | next {env mid stop : Env} {start after finish : World S} {before store later : Calendars}
      {x : Binding} {rest : List Action} :
      Bound strict r c env start before x mid after store →
      Executes strict r c mid after store rest stop finish later →
      Executes strict r c env start before (.plain x::rest) stop finish later
  | assertion {env mid stop : Env} {start after finish : World S} {before store later : Calendars}
      {call : Call} {d : Amount} {rest : List Action} {mode : Save} {i : ObjectId} :
      Returned strict r c env start before call d after store i →
      Stored strict env i mid mode →
      Executes strict r c mid after store rest stop finish later →
      Executes strict r c env start before (.assertion mode call::rest) stop finish later

theorem execute (strict : Bool) (live : Live r c.p w) (s : State r.prior c st e w a)
    (sc : Scope e xs) (ok : run c st xs = some last) :
    ∃ f t b, Executes strict r c e w a xs f t b ∧ Extension w a t b ∧ State r.prior c last f t b := by
  induction xs generalizing st e w a with
  | nil =>
    cases ok
    exact ⟨e,w,a,.done,same (World.unchanged _) _,s⟩
  | cons x xs ih =>
    rw [run] at ok
    obtain ⟨next,one,later⟩ := Shift.unpack ok
    cases x with
    | plain y =>
      rw [update] at one
      obtain ⟨v,src,one⟩ := Shift.unpack one
      cases one
      obtain ⟨f,t,b,step,ex,more,post⟩ := bindDate strict s sc src
      obtain ⟨z,u,h,rest,keep,final⟩ := ih (live.keep ex.kept) post more later
      exact ⟨z,u,h,.next step rest,ex.trans keep,final⟩
    | assertion mode call =>
      rw [update] at one
      obtain ⟨d,test,one⟩ := Shift.unpack one
      obtain ⟨t,b,step,ex⟩ := invoked strict live s test
      obtain ⟨i,result⟩ := returned step
      obtain ⟨f,save,more,post⟩ := stores strict i (s.extend ex) (xs := xs) sc one
      obtain ⟨z,u,h,rest,keep,final⟩ := ih (live.keep ex.kept) post more later
      exact ⟨z,u,h,.assertion result save rest,ex.trans keep,final⟩

open TemporalBuiltin (Target listed)

def Realized (strict : Bool) (c : Context) (xs : List Action) (r : Host)
    (w : World S) (store : Calendars) (target : Object) :=
  ∃ e f t b last, Prepared strict xs target e ∧ Executes strict r c e w store xs f t b ∧
    Extension w store t b ∧ State r.prior c last f t b ∧ last.tested = true ∧ run c {} xs = some last

structure Verified (strict : Bool) (c : Context) (xs : List Action) : Prop where
  duration : (Target.ctor "Duration").Listed
  fromDate : c.p.factory.Listed
  method : (Target.method c.p.kind.family.name true (method c.sub)).Listed
  concrete : Realized strict c xs TemporalDistance.Example.realm
    (TemporalDistance.Example.world c.p) (fun _ => none) {}
  execute : ∀ (S : Type) (r : Host) (w : World S) (store : Calendars) (target : Object),
    Live r c.p w → Allowed target → Realized strict c xs r w store target

theorem realized (strict : Bool) (ok : verify c xs) (live : Live r c.p w) (a : Calendars)
    (target : Object) (can : Allowed target) : Realized strict c xs r w a target := by
  obtain ⟨sep,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,decl,sc⟩ := setup (xs := xs) strict target sep can
  have start : State r.prior c {} e w a :=
    ⟨live.before,by intro q y h; cases h⟩
  split at hit
  · next last work =>
    obtain ⟨f,t,b,steps,ex,post⟩ := execute strict live start sc work
    exact ⟨e,f,t,b,last,decl,steps,ex,post,hit,work⟩
  · contradiction

theorem verified (strict : Bool) (ok : verify c xs) : Verified strict c xs :=
  ⟨listed rfl,listed (TemporalMerge.known c.p.kind).1,TemporalDistance.known c.p c.sub,
    realized strict ok (TemporalDistance.Example.live _) _ _ ⟨rfl,rfl⟩,
    fun _ _ _ a target live can => realized strict ok live a target can⟩

end JsProof.Test262.TemporalInterval
