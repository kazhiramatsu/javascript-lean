import FlowTemporalDistanceSimulate

/-!
Given a successful symbolic trace and a valid entry environment, a
deterministic function computes a representative of the concrete run.
The projection theorem exhibits this particular final world in both the
Flow trace and the original interleaved execution. No intermediate or
final candidate state is an input to the function.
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

open TemporalDistance (outer Allowed Live)
open TemporalMoveComposition (declarations prepare_iff)
variable {stop : Store}

def bindings (strict : Bool) (kind : TopLevel.Kind) (e : Env) (ks : List Key) : Option Env :=
  ks.foldlM (fun f k => f.declare (.script strict) k kind) e

theorem bindings_iff {kind : TopLevel.Kind} {ks : List Key} :
    TemporalPlans.Trace (declarations strict kind ks) e () f ↔
      bindings strict kind e ks = some f := by
  rw [TemporalPlans.trace_iff,declarations,bindings]
  exact Flow.Series.execute (fun {_ _ _} =>
    TemporalPlans.trace_iff.symm.trans TemporalMoveComposition.declare_iff)

def initial (strict : Bool) (xs : List Action) (target : Object) : Option Env := do
  let g ← bindings strict .constant ⟨target,[]⟩ (TemporalMove.names (outer xs))
  bindings strict .variable g (TemporalMove.globals (outer xs))

theorem initial_iff :
    initial strict xs target = some e ↔ TemporalMove.Prepared strict (outer xs) target e := by
  rw [initial,TemporalMove.Prepared]
  refine Assign.bind_some_iff.trans ?_
  exact exists_congr fun _ =>
    and_congr (bindings_iff.symm.trans TemporalMoveComposition.constants_iff)
      (bindings_iff.symm.trans TemporalMoveComposition.globals_iff)

def canonical (strict : Bool) (r : Host) (c : Context) (xs : List Action)
    (target : Object) (w : World S) (a : Calendars) : Option (Image S) := do
  let e ← initial strict xs target
  replay strict r c {} e w a xs

theorem canonical_result (strict : Bool) (syntactic : xs.all allowed)
    (live : Live r c.p w) (can : Allowed xs target) (a : Calendars)
    (distinct : TemporalDistance.separated xs)
    (trace : Segment c {} xs stop) (observed : stop.tested) :
    ∃ f t b, canonical strict r c xs target w a = some (f,t,b) ∧
      Pass (run strict c xs r target) w a t b ∧ TemporalMove.State r.prior c stop f t b ∧
      Executed strict c xs r target w a t b := by
  obtain ⟨e,decl,scope⟩ := TemporalMove.setup strict target (xs:=outer xs) distinct can
  have start : TemporalMove.State r.prior c {} e w a := ⟨live.before,by intro q y h; cases h⟩
  obtain ⟨f,t,b,image,steps,ext,state⟩ := replay_exact strict syntactic live start scope trace
  have runOK : Pass (run strict c xs r target) w a t b := by
    rw [run,capture_iff,choose_iff]
    exact ⟨e,before_iff.mpr ⟨prepare_iff.mpr decl,choose_iff.mpr ⟨f,
      after_iff.mpr ⟨steps,ext,stop,state,observed,trace⟩⟩⟩⟩
  exact ⟨f,t,b,Assign.bind_some_iff.mpr ⟨e,initial_iff.mpr decl,image⟩,runOK,state,
    (execution_iff syntactic).mp runOK⟩

end JsProof.Test262.TemporalDistanceComposition
