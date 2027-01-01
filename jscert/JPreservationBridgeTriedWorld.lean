import JPreservationBridgeTriedSyntax

/-!
Execution states in the edition-16 completion driver. Cleanup and
handler activity are retained as observable events alongside the two
conditional branches and at most two increments.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}


open Posted (Jump)
open Total.Heap
variable {n : Nat}

open JsProof.Test262.Completions.Flow (Condition Mutation)

def Route.enter (s : Completions.State) : Route → Completions.State
  | .cleanup => s.emit .finallyBlock
  | .handler r _ => s.emit (.caught r.value)
  | .both r _ => (s.emit (.caught r.value)).emit .finallyBlock

theorem Route.same (r : Route) (s : Completions.State) : (r.enter s).env = s.env := by
  cases r <;> rfl

def Program.ready (p : Program) (s : Completions.State) : Completions.State :=
  match Completions.lookup p.name s.env with
  | some _ => s
  | none =>
    {s with env := (p.name,.data .undef) :: s.env,log := s.log ++ [.reserve p.name (.data .undef)]}

def Program.zero (p : Program) (s : Completions.State) := (p.ready s).install p.name (.data (.num 0))
def Program.skipped (p : Program) (s : Completions.State) :=
  ((p.zero s).emit (.test true)).emit (.choose false)
def Program.one (p : Program) (s : Completions.State) := (p.skipped s).install p.name (.data (.num 1))
def Program.enter (p : Program) (s : Completions.State) :=
  p.route.enter (((p.one s).emit (.test true)).emit (.choose true))
def Program.two (p : Program) (s : Completions.State) := (p.enter s).install p.name (.data (.num 2))
def Program.last (p : Program) (s : Completions.State) :=
  if p.again then (p.two s).emit (.test false) else p.enter s

theorem Program.reserve (p : Program) (s : Completions.State) :
    Completions.Flow.prepare s [p.name] = some (p.ready s) ∧
    (Completions.lookup p.name (p.ready s).env).isSome = true := by
  rw [Completions.Flow.prepare,Completions.State.reserve,ready]
  cases found : Completions.lookup p.name s.env with
  | some val => exact ⟨rfl,by rw [found]; rfl⟩
  | none =>
    refine ⟨rfl,?_⟩
    change (Completions.lookup p.name ((p.name,.data .undef) :: s.env)).isSome = true
    rw [Completions.lookup,ite_eq_left rfl]
    rfl

theorem Program.setup (p : Program) (s : Completions.State) :
    (p.ready s).write p.name (.num 0) = some (p.zero s) := by
  rw [Completions.State.write,(p.reserve s).2]
  rfl



theorem Program.one_live (p : Program) (s : Completions.State) : Completions.lookup p.name (p.enter s).env =
    some (.data (.num 1)) := by
  rw [enter,Route.same]
  exact Completions.installed _ _ _

theorem Program.final_counter (p : Program) (s : Completions.State) :
    Completions.lookup p.name (p.last s).env = some (.data (.num (Numeric.finalNat p.again))) := by
  rw [last,Numeric.finalNat]
  split
  · exact Completions.installed _ _ _
  · exact p.one_live s

theorem Program.other (p : Program) (s : Completions.State) {x} (hne : p.name ≠ x) :
    Completions.lookup x (p.last s).env = Completions.lookup x s.env := by
  have original : Completions.lookup x (p.ready s).env = Completions.lookup x s.env := by
    simp only [ready]
    split
    · rfl
    · change Completions.lookup x ((p.name,.data .undef) :: s.env) = _
      rw [Completions.lookup,ite_eq_right hne]
  have skipped : Completions.lookup x (p.skipped s).env = Completions.lookup x s.env :=
    (Completions.other_name (p.ready s) (.data (.num 0)) hne).trans original
  have enter : Completions.lookup x (p.enter s).env = Completions.lookup x s.env := by
    rw [Program.enter,Route.same]
    exact (Completions.other_name (p.skipped s) (.data (.num 1)) hne).trans skipped
  rw [last]
  split
  · exact (Completions.other_name (p.enter s) (.data (.num 2)) hne).trans enter
  · exact enter

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
