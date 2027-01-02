import FlowClassRegExpClosureTrace
import FlowClassRegExpMatchInvoke
import Test262RegExpNamed

/-! An own callback wins over the inherited flag getter. The method lookup is repeated in the current lexical environment on every member call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpNamed.NamedFlow
open Objects
open RegExpClosures (Frame)
open RegExpClosures.ClosureFlow (engine engine_models accessPlan accesses CallsPlan Implements)
open StringFlags.FlagFlow (handler handles)
open StringScripts (State)

def read (x : Frame) : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun i self args =>
  if (x.method i).isSome then accessPlan x i self args
  else handler (scope x) i self args

def methods (x : Frame) := {engine x with getter := read x}

theorem models (x : Frame) :
    Flow.PatternProtocol.Models Flow.Linear.machine (methods x) (ops x).exec := by
  refine ⟨(engine_models x).conversion,?_,(engine_models x).builtin⟩
  intro i self args h out t
  dsimp only [methods,read,ops,getter]
  cases (x.method i).isSome with
  | true => exact accesses x i self args
  | false => exact handles (scope x) i self args

def request : CallsPlan := fun x i =>
  Flow.MatchSchedule.invoke (methods x) (accessPlan x) (ops x) (.object i)

theorem implemented : Implements request relation := by
  intro x i arg out t
  exact Flow.MatchSchedule.invoked (lib := ops x) (models x) (accesses x)

def Complete := RegExpClosures.ClosureFlow.Complete .matches request

theorem complete_iff {p} : Complete p ↔ Verified p :=
  RegExpClosures.ClosureFlow.complete_iff implemented

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpNamed.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpNamed.NamedFlow
