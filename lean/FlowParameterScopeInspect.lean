import FlowParameterScopeClosure
import FlowSeries
import Test262ParameterScopeRun

/-!
Global probes read the current binding and optionally invoke the saved
function. An assertion can advance the trace only after SameValue
succeeds, and never changes the store for the next probe.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ParameterScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region Closure Chain globals parameters variables)
open Values (Datum)
variable {s t : Store} {name : String} {env : Chain} {r : Region} {v : Datum}

open ParameterScope (Check)
variable {c : Check} {cs : List Check}

def probe (name : String) (call : Bool) : Code Store Datum :=
  (read name globals).bind fun cell =>
    match call,cell with
    | true,.function f => invoke f
    | false,.value v => .done v
    | _,_ => .blocked "unexpected probe binding"

theorem probe_eq (c : Check) (s : Store) :
    effect (probe c.name c.invoke) s = (c.actual s).map fun value => (value,s) := by
  rw [probe,sequence,read_eq,Check.actual]
  cases s.read c.name globals with
  | none => rfl
  | some cell =>
    cases c.invoke <;> cases cell <;> first | rfl | exact invoke_eq ..

def inspect (c : Check) : Code Store Unit :=
  (probe c.name c.invoke).bind fun v => insist (Harness.same v c.expected) (.done ())

theorem inspect_iff : Trace (inspect c) s () t ↔ c.accepts s = true ∧ s = t := by
  rw [Trace,trace_iff,inspect,sequence,probe_eq,Check.accepts]
  cases c.actual s with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some v =>
    dsimp only [Option.map,Bind.bind,Option.bind,Option.any]
    cases Harness.same v c.expected with
    | false => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
    | true => exact ⟨(fun h => ⟨rfl,(Prod.mk.inj (Option.some.inj h)).2⟩),
        fun ⟨_,e⟩ => e ▸ rfl⟩

theorem observed_iff : c.accepts s = true ↔ ParameterScope.Observed s c := by
  refine ⟨ParameterScope.observed,?_⟩
  intro seen
  cases seen with
  | direct read =>
    rw [Check.accepts,Check.actual]
    dsimp only
    rw [read]; exact (Harness.same_iff _ _).mpr rfl
  | invoked read result =>
    rw [Check.accepts,Check.actual]
    dsimp only
    rw [read]; dsimp only [Bind.bind,Option.bind]
    rw [result]; exact (Harness.same_iff _ _).mpr rfl

def verify := Flow.Series.compile inspect

theorem verify_iff : Trace (verify cs) s () t ↔
    cs.all (Check.accepts s) = true ∧ s = t := by
  induction cs with
  | nil => rw [verify,Flow.Series.compile,done_iff,List.all_nil,and_iff_right rfl,and_iff_right rfl]
  | cons c cs ih =>
    rw [verify,Flow.Series.compile,then_iff,List.all_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨mid,first,last⟩
      obtain ⟨ok,rfl⟩ := inspect_iff.mp first
      obtain ⟨rest,same⟩ := ih.mp last
      exact ⟨⟨ok,rest⟩,same⟩
    · rintro ⟨⟨ok,rest⟩,same⟩
      exact ⟨_,inspect_iff.mpr ⟨ok,rfl⟩,ih.mpr ⟨rest,same⟩⟩

theorem checks_iff : Trace (verify cs) s () s ↔ ParameterScope.AllObserved s cs := by
  rw [verify_iff,and_iff_left rfl]
  refine ⟨ParameterScope.all_observed,?_⟩
  intro all
  induction all with
  | done => rfl
  | next first _ ih =>
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨observed_iff.mpr first,ih⟩

end JsProof.Test262.ParameterScopeComposition
