import FlowClassInheritedDispatch
import FlowClassInheritedInterrupt

/-! Lift the invocation result to the enclosing assertion. Error checks
    inspect the post-call heap and cannot reset mutations or consume events. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.InheritedScripts.InheritFlow
open Objects CallbackScripts
open Flow (Runs)
open Flow.Linear (effect sequence emit insist fetch)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (allow found given receiving changed)
open Flow.Linear.Commands (receipt)
open Flow.Callback.Profile (machine Accounts Performs bounded)
open Flow.Callback.Profile.LinearStore (wrap framed)
open Objects.ArrayCallback (Event Trail Executes)

open Flow.Callback.Profile (modify require)
open Flow.Callback.Profile.Terminal (Segment segment)

theorem receiver {fs h log d c t seen}
    (path : Invocation fs h log d c t seen) :
    ∃ i r start tr, Resolves h d.method i ∧
      Get noCalls h i (key d.method) (.object i) h.nodes.length
        (.normal (.object (methodId d.method)),h) ∧
      d.request h = some (r,start) ∧ r.receiver = Objects.Value.object i ∧
      Executes (CallbackScripts.ops fs) start r tr ∧ Segment (CallbackScripts.ops fs) start r tr ∧
      c = tr.result ∧ t = tr.heap ∧ seen = tr.events.reverse ++ log := by
  obtain ⟨r,start,tr,req,exec,_,rfl,rfl,rfl⟩ := trace_iff.mp path
  have read := req
  rw [Dispatch.request] at read
  obtain ⟨i,hit,rest⟩ := Assign.bind_some_iff.mp read
  have link := resolve_iff.mp hit
  refine ⟨i,r,start,tr,link,link.get,req,?_,exec,segment exec,rfl,rfl,rfl⟩
  obtain ⟨⟨args,_⟩,_,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  cases args <;> rfl

def observe (fs : Table) (what : Observe) (out : Objects.Completion V) : Job Unit :=
  match what,out with
  | .drop,.normal _ => .done ()
  | .bind name,.normal v => modify fun h => some (SearchEffects.bindName h name v)
  | .truth,.normal (.primitive (.flag true)) => .done ()
  | .same neg expected,.normal x =>
    (CallbackComposition.expression fs expected).bind fun y =>
      require fun _ => ArrayScripts.same neg x y
  | .throws err,status => require fun t => SearchEffects.matchesError t err status
  | _,_ => .blocked "unexpected completion"

theorem accepts (fs what c h) :
    Flow.Callback.Profile.Performs (CallbackScripts.ops fs) h (observe fs what c)
      (what.accept fs (c,h)) := by
  cases what with
  | throws err => exact .require (fun t => SearchEffects.matchesError t err c)
  | drop => cases c with
    | normal => exact .pure
    | _ => exact .blocked _
  | bind name => cases c with
    | normal v => exact .modify (fun t => some (SearchEffects.bindName t name v))
    | _ => exact .blocked _
  | same neg expected =>
    cases c with
    | normal x =>
      rw [observe,Observe.accept]
      apply (CallbackComposition.expression_exact expected).thenPair
      intro y t
      exact .require (fun _ => ArrayScripts.same neg x y)
    | _ => exact .blocked _
  | truth =>
    cases c with
    | normal v =>
      cases v with
      | primitive d =>
        cases d with
        | flag b =>
          cases b with
          | true => exact .pure
          | false => exact .blocked _
        | _ => exact .blocked _
      | _ => exact .blocked _
    | _ => exact .blocked _

def brandCheck (id : String) (expected : Bool) : Code Unit :=
  .read fun h => fetch (SearchEffects.lookup h id) fun v =>
    if brand h v = some (.normal expected) then .done ()
    else .blocked "wrong array brand"

theorem checked_brand (fs h id expected) :
    effect (brandCheck id expected) h = (step fs h (.brand id expected)).map receipt := by
  rw [brandCheck,effect,step]
  apply found
  intro v
  by_cases ok : brand h v = some (.normal expected)
  · rw [ite_eq_left ok,ite_eq_left ok]; rfl
  · rw [ite_eq_right ok,ite_eq_right ok]; rfl

def command (fs : Table) : Command → Job Unit
  | .plain s => CallbackComposition.statement fs s
  | .method d => (call fs d).bind (observe fs d.result)
  | .brand id expected => wrap (brandCheck id expected)

theorem command_exact (fs s h) :
    Flow.Callback.Profile.Performs (CallbackScripts.ops fs) h (command fs s) (step fs h s) := by
  cases s with
  | plain s => exact CallbackComposition.exact_step s
  | brand id b => exact Flow.Callback.Profile.LinearStore.performs (checked_brand fs h id b)
  | method d =>
    rw [command,step]
    exact (call_exact d).thenPair fun c t => accepts fs d.result c t

theorem caught {fs h log err t seen} {d : Dispatch} (throws : d.result = Observe.throws err) :
    Flow.VM.Trace (runtime fs).expand
        (Flow.VM.start (command fs (.method d)) ⟨h,log⟩) (Flow.VM.start (.done ()) ⟨t,seen⟩) ↔
    ∃ r start tr, d.request h = some (r,start) ∧ Executes (CallbackScripts.ops fs) start r tr ∧
      tr.events.length ≤ SearchScripts.budget ∧ Segment (CallbackScripts.ops fs) start r tr ∧
      SearchEffects.matchesError t err tr.result = true ∧
      t = tr.heap ∧ seen = tr.events.reverse ++ log := by
  rw [Flow.VM.execution_iff,command,Runs.bind_iff,throws]
  constructor
  · rintro ⟨c,⟨mid,events⟩,ran,accepted⟩
    obtain ⟨r,start,tr,req,exec,limit,rfl,rfl,rfl⟩ :=
      trace_iff.mp (Flow.VM.execution_iff.mpr ran)
    rw [observe,require,Runs.read_iff] at accepted
    dsimp only at accepted
    cases ok : SearchEffects.matchesError tr.heap err tr.result with
    | true =>
      rw [ok] at accepted
      obtain ⟨_,eq⟩ := Runs.done_iff.mp accepted
      cases eq
      exact ⟨_,_,_,req,exec,limit,segment exec,ok,rfl,rfl⟩
    | false => rw [ok] at accepted; cases accepted
  · rintro ⟨r,start,tr,req,exec,limit,_,ok,rfl,rfl⟩
    refine ⟨tr.result,_,Flow.VM.execution_iff.mp (trace_iff.mpr
      ⟨r,start,tr,req,exec,limit,rfl,rfl,rfl⟩),?_⟩
    rw [observe,require,Runs.read_iff]
    dsimp only
    rw [ok]
    exact .done

end JsProof.Test262.InheritedScripts.InheritFlow
