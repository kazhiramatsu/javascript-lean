import FlowSwitchMatchSelect
import FlowTryLoopRun
import Test262SwitchMatchBody

/-!
An ordinary clause writes only the cell component. A nested switch
uses the same whole state for its selectors and consumes its own
unlabelled break before the following statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SwitchMatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open SwitchMatch (V Term Key numeric)
open TryFlowComposition (Implements Block)
open GeneratorMeta (strict)
variable {s t : World} {v : V} {k : Key} {r : TryFlow.Result Atom}
open SwitchMatch (Body Clause Simple Frame)
open TryLoopComposition (build builds)

def cells : Projection TryLoop.Store World :=
  projection SwitchMatch.State.cells (fun w st => {w with cells := st})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def execute (p : TryLoop.Stmt) : Block World Atom := cells.lift id (build p [])

theorem execute_eq (p : TryLoop.Stmt) : Implements (execute p) (SwitchMatch.execute p) := by
  intro s
  rw [execute,lift_eq,builds p [],SwitchMatch.execute]
  change Option.map _ (TryLoop.compile p [] s.cells) = _
  cases TryLoop.compile p [] s.cells with
  | none => rfl
  | some step => cases step; rfl

def inside (x : V) (cs : List Simple) :=
  CaseBlockComposition.run .undef (selector x) execute cs

theorem inside_eq (x : V) (cs : List Simple) :
    Implements (inside x cs) (CaseBlock.run .undef (SwitchMatch.selector x) SwitchMatch.execute cs) :=
  CaseBlockComposition.run_eq (selector_eq x) execute_eq _ _

def body (x : V) : Body → Block World Atom
  | .update p => execute p
  | .nested cs tail => TryFlowComposition.follow (inside x cs) (execute tail)

theorem body_eq (x : V) : CaseBlockComposition.Bodies (body x) (SwitchMatch.body x) := by
  intro b
  cases b with
  | update p => exact execute_eq p
  | nested cs tail =>
    intro s
    rw [body,TryFlowComposition.follow_eq (inside_eq x cs) (execute_eq _),
      TryFlowComposition.append,SwitchMatch.body]
    apply continue_eq
    rintro ⟨out,u⟩
    cases out with
    | normal slot => cases slot <;> rfl
    | _ => rfl

def dispatch (x : V) (cs : List Clause) :=
  CaseBlockComposition.run .undef (selector x) (body x) cs

theorem dispatch_eq (x : V) (cs : List Clause) :
    Implements (dispatch x cs)
      (CaseBlock.run .undef (SwitchMatch.selector x) (SwitchMatch.body x) cs) :=
  CaseBlockComposition.run_eq (selector_eq x) (body_eq x) _ _

theorem dispatch_iff {cs : List Clause} : Trace (dispatch v cs) s r t ↔
    CaseBlock.Execution .undef (SwitchMatch.selector v) (SwitchMatch.body v) cs s (r,t) :=
  CaseBlockComposition.run_iff (selector_eq _) (body_eq _)

theorem preserves {cs : List Clause} (run : Trace (dispatch v cs) s r t) :
    SwitchMatch.Frame s t :=
  SwitchMatch.run_frame (SwitchMatch.keeps_body v) (dispatch_iff.mp run)

end JsProof.Test262.SwitchMatchComposition
