import FlowVariableHoistLayout
import FlowEvalInterval

/-!
An ordinary Script allocates every binding before the first probe.
A delayed declaration performs its first read before checking the
direct eval interval, creates a configurable binding only on entry,
then executes the same copy probes. Both programs expose their
result and actual global object to following code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableHoistComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key)
open GeneratorMeta (V key)
open ReturnFlowComposition (follow follow_eq)
open FunctionResolutionComposition (Statement self self_eq fill fill_eq)
open TryFlowComposition (protect protect_eq Implements)
open VariableHoist (Layout declarations slot allocate reference failure Mode)
variable {p : VariableHoist.Program} {mode : Mode} {g t : Object} {checks : List (List Key)}

open FunctionResolutionComposition (reserve_iff)
variable {body : Layout} {first : Key} {name : String} {last : List Key} {r : TryFlow.Result V}

def early (checks : List (List Key)) (body : Layout) : Statement :=
  (fill false (declarations body)).bind fun _ =>
    (suite checks).bind fun _ => layout body

theorem early_iff :
    Trace (early checks body) {} r t ↔
      VariableHoist.Passed (allocate false (declarations body)) checks ∧
      r = .normal (slot body) ∧ t = allocate false (declarations body) := by
  rw [early,then_iff]
  constructor
  · rintro ⟨g,reserved,rest⟩
    have installed : g = allocate false (declarations body) := reserve_iff.mp reserved
    subst g
    obtain ⟨u,read,done⟩ := then_iff.mp rest
    obtain ⟨ok,rfl⟩ := suite_iff.mp read
    exact ⟨ok,layout_iff.mp done⟩
  · rintro ⟨ok,final⟩
    exact ⟨_,reserve_iff.mpr rfl,then_iff.mpr
      ⟨_,suite_iff.mpr ⟨ok,rfl⟩,layout_iff.mpr final⟩⟩

def evalInstall (strict : Bool) (name : String) : Code Object Unit :=
  (EvalInterval.route strict [[]] name).bind fun
  | .caller => fill true [key name]
  | _ => .blocked "declaration cannot enter the caller"

theorem eval_eq (strict name g) :
    store (evalInstall strict name) g =
      if strict then none else some (VariableHoist.populate true g [key name]) := by
  rw [evalInstall,store_bind,EvalInterval.route_eq]
  cases strict
  · exact fill_eq ..
  · rfl

theorem eval_iff :
    Trace (evalInstall false name) {} () t ↔
      ScopeEval.Instantiated false [[]] name .caller ∧ VariableHoist.duringEval name = some t := by
  rw [Trace,store_trace,eval_eq,(VariableHoist.during_eval name).2]
  exact ⟨fun e => ⟨(VariableHoist.during_eval _).1,e⟩,fun h => h.2⟩

def delayed (first : Key) (name : String) (last : List Key) : Statement :=
  insist (decide (first = key name)) <|
    (self first).bind fun
    | .thrown e => insist (decide (e = reference)) <|
      (evalInstall false name).bind fun _ => probe last
    | _ => .blocked "declaration visible before eval"

theorem delayed_iff :
    Trace (delayed first name last) {} r t ↔
      first = key name ∧
      VariableHoist.observe last (allocate true [key name]) = some (r,t) := by
  rw [Trace,trace_iff,delayed,test]
  by_cases same : first = key name
  · subst first
    rw [decide_eq_true rfl,sequence,self_eq,VariableHoist.self_missing rfl]
    dsimp only [Bind.bind,Option.bind,guard,Pure.pure,ite_true]
    rw [test,decide_eq_true rfl,resume,eval_eq]
    dsimp only [Bind.bind,Option.bind,guard,Pure.pure,ite_true]
    change effect (probe last) (allocate true [key name]) = some (r,t) ↔ _
    rw [probe_eq]
    exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  · rw [decide_eq_false same]
    exact ⟨(fun no => nomatch no),fun h => False.elim (same h.1)⟩

end JsProof.Test262.VariableHoistComposition
