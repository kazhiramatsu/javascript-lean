import FlowVariableHoistProbe

/-!
Declaration discovery includes the catch branch and even the
declaration after a break. Execution reaches only the selected
control path. The one- and two-tick budgets are inherited unchanged.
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

open TryLoopComposition (Actions Models pump pump_eq)

def empty : Statement := .done (.normal none)

def stop : Statement := .done (.stop none none)

def loop (test : Bool) (body : Statement) : Actions Object V :=
  ⟨.done test,body,.done ()⟩

theorem forever {x : Statement} {a : VariableHoist.Action} (body : Implements x a) :
    Models (loop true x) (VariableHoist.forever a) :=
  ⟨fun _ => rfl,body,fun _ => rfl⟩

theorem once : Models (loop false empty) VariableHoist.once :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def layout : Layout → Statement
  | .bare _ => empty
  | .inside b c => protect .undef (layout b) (some fun _ => layout c) none
  | .once _ => pump (loop false empty) 2 false .undef
  | .header _ => follow empty (pump (loop true stop) 1 true .undef)
  | .afterBreak _ => pump (loop true (follow stop empty)) 1 true .undef

theorem layout_eq (tree : Layout) : Implements (layout tree) (VariableHoist.execute tree) := by
  induction tree with
  | bare => intro g; rfl
  | inside b c ih rescue =>
    exact protect_eq (k := some fun _ => layout c) (f := none)
      (c := some fun _ => VariableHoist.execute c) (d := none) ih (fun _ => rescue) trivial .undef
  | once => exact pump_eq once 2 false .undef
  | header =>
    have stopped : Implements stop VariableHoist.stop := fun _ => rfl
    exact follow_eq (a := TryFlow.empty) (x := empty) (fun _ => rfl)
      (pump_eq (forever stopped) 1 true .undef)
  | afterBreak =>
    have stopped : Implements (follow stop empty)
        (BlockAbrupt.follow VariableHoist.stop TryFlow.empty) :=
      follow_eq (a := VariableHoist.stop) (x := stop) (b := TryFlow.empty) (y := empty)
        (fun _ => rfl) (fun _ => rfl)
    exact pump_eq (forever stopped) 1 true .undef

theorem layout_iff {tree : Layout} {r : TryFlow.Result V} :
    Trace (layout tree) g r t ↔ r = .normal (slot tree) ∧ t = g := by
  rw [Trace,trace_iff,layout_eq tree,VariableHoist.no_effect,Option.some.injEq,Prod.mk.injEq]
  exact and_congr eq_comm eq_comm

end JsProof.Test262.VariableHoistComposition
