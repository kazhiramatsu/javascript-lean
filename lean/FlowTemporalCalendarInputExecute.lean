import FlowTemporalCalendarInputPost

/-!
Construct the optional shared receiver from the program, then bind
that exact result into the program body. A live input suffices to
derive the context for *every* trace through the first stage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInputComposition
open Objects Objects.Temporal TemporalCalendarInput
open TemporalInvalid (Realm Ready text)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalCalendar (Cell Row Sample)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalFuture (calendarIndex literals)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalCalendarInput.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x y : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
  {a : Intrinsics} {q : Route} {l d : List Literal} {arg : V} {fault : Fault}
open TemporalTextComposition (pick pick_iff)
open TemporalFutureComposition (resolve resolve_iff gate gate_iff Enters getter getter_iff)
open TopLevel (Env)
variable {e b : Env} {scriptBody : Script}
open TemporalFutureComposition (Growth add creation exception array_growth tuple_growth
  walk_growth literal_growth rowObjects rowSymbols setup_growth)


def compile (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics)
    (p : TemporalCalendarInput.Program) : CodePair S :=
  (Flow.Counter.right (TemporalFutureComposition.setup r p.route.site.binding)).bind fun i =>
    .read fun state => scriptPlan strict state.1.target env r a p.route i p.script

def Executes (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics)
    (p : TemporalCalendarInput.Program) (e : Env) (w : World S) (b : Env) (t : World S) :=
  Flow.Counter.Trace (compile strict env r a p) (e,w) () (b,t)

theorem setup_context (ok : Checked p) (live : Live r a p.route w)
    (made : TemporalFuture.Setup r w p.route.site.binding i u) :
    Context r a p.route i u := by
  obtain ⟨j,z,initial,ctx,ext⟩ := TemporalFuture.setup live.fn ok.site
  have test : Trace (TemporalFutureComposition.setup r p.route.site.binding) w j z :=
    trace_iff.mpr (TemporalFutureComposition.setup_iff.mpr initial)
  obtain ⟨rfl,rfl⟩ := TemporalWorld.unique test
    (trace_iff.mpr (TemporalFutureComposition.setup_iff.mpr made))
  exact ⟨live.more ext,ctx,ok.site⟩

theorem execution_iff (ok : Checked p) (live : Live r a p.route w) :
    Executes strict env r a p e w b t ↔
      b = after e p.script ∧ Executed strict env r a p w t := by
  rw [Executes,compile,Flow.Counter.bind_iff]
  constructor
  · rintro ⟨i,⟨e₁,u⟩,setup,tail⟩
    obtain ⟨rfl,run⟩ := right_iff.mp setup
    have made := TemporalFutureComposition.setup_iff.mp run
    rw [Flow.Counter.trace_iff,Runs.read_iff,← Flow.Counter.trace_iff] at tail
    obtain ⟨same,steps⟩ := (script_iff ok.legal).mp tail
    exact ⟨same,i,u,made,setup_context ok live made,steps,
      World.append (setup_growth made).extendsHeap (run_growth steps).extendsHeap⟩
  · rintro ⟨same,i,u,made,_,steps,_⟩
    refine ⟨i,(e,u),right_iff.mpr ⟨rfl,TemporalFutureComposition.setup_iff.mpr made⟩,?_⟩
    rw [Flow.Counter.trace_iff,Runs.read_iff,← Flow.Counter.trace_iff]
    exact (script_iff ok.legal).mpr ⟨same,steps⟩

theorem projection (ok : Checked p) (live : Live r a p.route w)
    (run : Executes strict env r a p e w b t) :
    b.target = e.target ∧ Executed strict env r a p w t ∧
      Growth w t (allocations p) (symbols p.script) := by
  obtain ⟨rfl,executed⟩ := (execution_iff ok live).mp run
  exact ⟨by cases p.script <;> rfl,executed,post executed⟩

theorem determined (ok : Checked p) (live : Live r a p.route w)
    (one : Executed strict env r a p w t) (two : Executed strict env r a p w u) :
    t = u := by
  let e : Env := ⟨{},[]⟩
  have trace := (execution_iff (e:=e) ok live).mpr ⟨rfl,one⟩
  exact (Prod.mk.inj (Flow.Counter.unique trace ((execution_iff ok live).mpr ⟨rfl,two⟩)).2).2

end JsProof.Test262.TemporalCalendarInputComposition
