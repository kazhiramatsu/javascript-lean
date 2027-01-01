import FlowTemporalSpanSeriesBody

/-!
An invocation only receives the two offsets left open by the slot model.
Object identifiers, payloads, text operands, result fields and heap transitions
come from the live bindings, settings and calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeriesComposition
open Objects Objects.Temporal TemporalSpanSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound Env Context)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalShiftSeries (Host Api)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u v z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict since : Bool} {q : Query} {s : Units}
  {d : Duration} {ctx : Context} {loc dest : Env ObjectId} {bag : Bag} {sys : Machine S}
  {arg : Operand} {p : TemporalSpanSeries.Program} {src : Source} {x : String} {value : V}

open TemporalInvalidComposition (member member_step)
open TemporalWorld (path_step)
open TemporalDelta (site)
open TemporalPrecision (get)

abbrev Hint := Int × Int
variable {hint : Hint}

def matchesSite (ctx : Context) (a : Point) (q : Query) :=
  decide (a.payload.family = ctx.family ∧ q.since = ctx.since)

theorem site_iff : matchesSite ctx a q = true ↔ site a q.since = ctx.site := by
  rw [matchesSite,decide_eq_true_eq,TemporalDelta.site,Context.site,TemporalInvalid.Site.mk.injEq]
  apply and_congr_right'
  cases q.since <;> cases ctx.since <;> decide

def invoke (strict : Bool) (ctx : Context) (r : Realm) (fn : ObjectId)
    (loc : Env ObjectId) (x : String) (arg : Operand) (q : Query) (hint : Hint) : Code S Unit :=
  (pick (get x loc)).bind fun i =>
    (fetch r i hint.1).bind fun a =>
      seq (ensure (matchesSite ctx a q)) <|
        seq (TemporalWorld.path strict {} r.root r.fn (site a q.since).target) <|
          seq (ensure (r.calls r.fn)) <|
            seq (member r (site a q.since) i) <|
              (readOperand r loc hint.2 arg).bind fun pair => applyMethod r fn a pair.2 i pair.1 q

def Invoked (strict : Bool) (ctx : Context) (r : Realm) (fn : ObjectId)
    (loc : Env ObjectId) (x : String) (arg : Operand) (q : Query) (hint : Hint)
    (w z : World S) : Prop :=
  ∃ i a b value, get x loc = some i ∧ site a q.since = ctx.site ∧
    a.offset = hint.1 ∧ Aligned arg b hint.2 ∧ Call strict r fn a b i loc arg value q w z

theorem invoke_iff : Flow.Runs sys (invoke strict ctx r fn loc x arg q hint) w () z ↔
    Invoked strict ctx r fn loc x arg q hint w z := by
  rw [invoke,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨i,_,read,rest⟩
    obtain ⟨key,rfl⟩ := pick_iff.mp read
    obtain ⟨a,_,recv,body⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨held,left,rfl⟩ := fetch_iff.mp recv
    rw [test_step,site_iff,path_step,test_step,member_step,Flow.Runs.bind_iff] at body
    obtain ⟨atSite,got,callable,lookup,⟨value,b⟩,_,right,tail⟩ := body
    obtain ⟨given,link,rfl⟩ := operand_iff.mp right
    obtain ⟨opt,t,u,v,setup,entered,receiver,s,d,seen,⟨id,made,slot⟩,ok⟩ := body_iff.mp tail
    exact ⟨i,a,b,value,key,atSite,left,link,held,got,callable,lookup,given,
      opt,t,u,v,s,d,id,setup,entered,receiver,given.kept setup.before,seen,made,slot,ok⟩
  · rintro ⟨i,a,b,value,key,atSite,left,link,call⟩
    obtain ⟨opt,t,u,v,s,d,id,setup,entered,receiver,_,seen,made,slot,ok⟩ := call.invoke
    refine ⟨i,w,pick_iff.mpr ⟨key,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨a,w,fetch_iff.mpr ⟨call.held,left,rfl⟩,?_⟩⟩
    rw [test_step,site_iff,path_step,test_step,member_step,Flow.Runs.bind_iff]
    exact ⟨atSite,call.resolved,call.callable,call.lookup,(value,b),w,
      operand_iff.mpr ⟨call.supplied,link,rfl⟩,body_iff.mpr
        ⟨opt,t,u,v,setup,entered,receiver,s,d,seen,⟨id,made,slot⟩,ok⟩⟩

end JsProof.Test262.TemporalSpanSeriesComposition
