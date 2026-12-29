import Test262TemporalDistanceRead

/-!
Once lexical cells are created, declarations initialize them in order.
Assertions carry the heap and calendars into the next statement.
The result includes a concrete witness for each Script mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistance
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Store State seek storedDate Scope)
open Options (Measure)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalMove (Operand left receiver Receiver)
open TemporalOptions (Request)
open TemporalMerge (put)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {d : Amount} {i j : ObjectId} {v z : DateValue}
  {strict : Bool} {x : Text} {unit : Measure}
open TemporalMove (Statement)
open TemporalBuiltin (Target listed)
variable {xs : List Action} {last : Store}
inductive Executes (strict : Bool) (r : Host) (c : Context) :
    Env → World S → Calendars → List Action → Env → World S → Calendars → Prop where
  | done {env : Env} {start : World S} {store : Calendars} :
      Executes strict r c env start store [] env start store
  | next {env mid stop : Env} {start after finish : World S} {before store later : Calendars}
      {item : Statement} {rest : List Action}
      (step : TemporalMove.Effect strict r.prior c env start before mid after store item)
      (tail : Executes strict r c mid after store rest stop finish later) :
      Executes strict r c env start before (.plain item::rest) stop finish later

  | assertion {env stop : Env} {start after finish : World S} {before store later : Calendars}
      {call : Call} {d : Amount} {rest : List Action}
      (step : Invoked strict r c env start before call d after store)
      (tail : Executes strict r c env after store rest stop finish later) :
      Executes strict r c env start before (.assertion call::rest) stop finish later

theorem execute (strict : Bool) (live : Live r c.p w) (s : State r.prior c st e w a) (sc : Scope st e (outer xs))
    (ok : run c st xs = some last) :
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
      obtain ⟨f,t,b,step,ex,more,post⟩ := TemporalMove.progress (head := y) (xs := outer xs)
        strict s sc one
      obtain ⟨z,u,h,rest,keep,final⟩ := ih (live.keep ex.kept) post more later
      exact ⟨z,u,h,.next step rest,ex.trans keep,final⟩
    | assertion call =>
      rw [update] at one
      obtain ⟨d,test,one⟩ := Shift.unpack one
      cases one
      obtain ⟨t,b,step,ex⟩ := invoked strict live s test
      have post : State r.prior c {st with tested := true} e t b :=
        (s.extend ex).locals rfl (fun h => h)
      obtain ⟨z,u,h,rest,keep,final⟩ := ih (live.keep ex.kept) post sc later
      exact ⟨z,u,h,.assertion step rest,ex.trans keep,final⟩

def Allowed (xs : List Action) (target : Object) := TemporalMove.Allowed (outer xs) target

def Realized (strict : Bool) (c : Context) (xs : List Action) (r : Host)
    (w : World S) (store : Calendars) (target : Object) :=
  ∃ e f t b last, TemporalMove.Prepared strict (outer xs) target e ∧ Executes strict r c e w store xs f t b ∧
    Extension w store t b ∧ State r.prior c last f t b ∧ last.tested = true ∧ run c {} xs = some last

structure Verified (strict : Bool) (c : Context) (xs : List Action) : Prop where
  duration : (Target.ctor "Duration").Listed
  fromDate : c.p.factory.Listed
  method : (Target.method c.p.kind.family.name true (method c.sub)).Listed
  concrete : Realized strict c xs Example.realm
    (Example.world c.p) (fun _ => none) {}
  execute : ∀ (S : Type) (r : Host) (w : World S) (store : Calendars) (target : Object),
    Live r c.p w → Allowed xs target → Realized strict c xs r w store target

theorem realized (strict : Bool) (ok : verify c xs) (live : Live r c.p w) (a : Calendars)
    (target : Object) (can : Allowed xs target) : Realized strict c xs r w a target := by
  obtain ⟨sep,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,decl,sc⟩ := TemporalMove.setup (xs := outer xs) strict target sep can
  have start : State r.prior c {} e w a :=
    ⟨live.before,by intro q y h; cases h⟩
  split at hit
  · next last work =>
    obtain ⟨f,t,b,steps,ex,post⟩ := execute strict live start sc work
    exact ⟨e,f,t,b,last,decl,steps,ex,post,hit,work⟩
  · contradiction

theorem known (p : Params) (since : Bool) :
    (Target.method p.kind.family.name true (method since)).Listed := by
  apply listed
  obtain ⟨_,k⟩ := p
  cases k <;> cases since <;> rfl

theorem verified (strict : Bool) (ok : verify c xs) : Verified strict c xs :=
  ⟨listed rfl,listed (TemporalMerge.known c.p.kind).1,known c.p c.sub,
    realized strict ok (Example.live _) _ _ (fun _ => ⟨rfl,rfl⟩),
    fun _ _ _ a target live can => realized strict ok live a target can⟩

end JsProof.Test262.TemporalDistance
