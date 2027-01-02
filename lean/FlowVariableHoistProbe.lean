import FlowFunctionResolutionCells
import FlowTryLoopPath
import FlowReturnFlowCall
import Test262VariableHoist

/-!
Copy each variable back after reading its own right-hand side.
A missing first read prevents every later write. A catch replaces
the reference error with the script's failure, retaining the store.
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

def copies : List Key → Statement
  | [] => .done (.normal none)
  | [k] => self k
  | k::q::ks => follow (self k) (copies (q::ks))

theorem copies_eq (ks) (g : Object) :
    effect (copies ks) g = VariableHoist.copies ks g := by
  induction ks generalizing g with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => exact self_eq ..
    | cons q rest => exact follow_eq (self_eq _) ih g

def probe (ks : List Key) : Statement :=
  protect .undef (copies ks) (some fun _ => .done (.thrown VariableHoist.failure)) none

theorem probe_eq (ks g) :
    effect (probe ks) g = VariableHoist.observe ks g :=
  protect_eq (a := VariableHoist.copies ks) (x := copies ks)
    (k := some fun _ => .done (.thrown VariableHoist.failure)) (f := none)
    (c := some fun _ => TryFlow.raise VariableHoist.failure) (d := none)
    (copies_eq ks) (fun _ _ => rfl) trivial _ g

def suite : List (List Key) → Code Object Unit
  | [] => .done ()
  | ks::rest => (probe ks).bind fun
    | .normal (some (.primitive .undef)) => suite rest
    | _ => .blocked "variable copy failed"

theorem suite_eq (flag xs checks) :
    let g := allocate flag xs
    store (suite checks) g = if VariableHoist.allReady g checks then some g else none := by
  dsimp only
  induction checks with
  | nil => rfl
  | cons ks rest ih =>
    rw [suite,store_bind,probe_eq,VariableHoist.observation,VariableHoist.allReady]
    cases VariableHoist.ready (allocate flag xs) ks
    · rfl
    · exact ih

theorem suite_iff {flag xs} :
    Trace (suite checks) (allocate flag xs) () t ↔
      VariableHoist.Passed (allocate flag xs) checks ∧ allocate flag xs = t := by
  rw [Trace,store_trace,suite_eq,← VariableHoist.allReady_iff]
  cases VariableHoist.allReady (allocate flag xs) checks
  · exact ⟨(fun no => nomatch no),(fun no => nomatch no.1)⟩
  · exact ⟨fun h => ⟨rfl,Option.some.inj h⟩,fun h => congrArg some h.2⟩

end JsProof.Test262.VariableHoistComposition
