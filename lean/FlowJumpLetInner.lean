import FlowJumpLetSimple

/-!
The inner loop owns the y binding. An outer continue skips the
last y copy and the final condition test. On either route only the
shared count crosses back into the outer frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpLetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpLet (Simple Nested Body initial shadow ticks innerResult output)
variable {s t : World} {p : Script} {r : TryFlow.Result V} {n fuel : Nat}
  {x : Block World V} {a : JumpLet.Action}

def branch : Block World V :=
  IfChoiceComposition.select .undef truth
    (.read fun s => .done (.ok (flag (strict (num s.index) (num 2)))))
    (.done (.next (some "outer") none)) (.done (.normal none))

theorem branch_eq : Implements branch JumpLet.branch := by
  intro s
  unfold branch JumpLet.branch
  apply IfChoiceComposition.select_eq <;> intro _ <;> rfl

def inside (op : Nested) : Block World V :=
  .read fun s => (bump 1).bind fun _ =>
    match op with
    | .within => .done (.next none (some (num s.total)))
    | .after => .done (.normal (some (num s.total)))
    | .outward => branch

theorem inside_eq (op : Nested) : Implements (inside op) (JumpLet.inside op) := by
  intro s
  unfold inside
  rw [effect,sequence,bump_eq]
  cases op with
  | outward => exact branch_eq (s.bump 1)
  | _ => rfl

def loopY (op : Nested) := loop 2 [] (inside op)
def inner (op : Nested) (fuel : Nat) := pump (loopY op) fuel true .undef

theorem modelY (op : Nested) : Models (loopY op) (JumpLet.inner op) :=
  model (inside_eq op) 2 []

theorem inner_trace (op : Nested) (n : Nat) :
    Execution (loopY op) (ticks op) true .undef (initial n) (innerResult op n) :=
  (TryLoopComposition.execution_iff (modelY op)).mpr (JumpLet.inner_trace op n)

theorem exact_inner (op : Nested) (n fuel : Nat) :
    effect (inner op fuel) (initial n) =
      if ticks op ≤ fuel then some (innerResult op n) else none :=
  TryLoopComposition.exact (modelY op) (inner_trace op n) fuel

def nested (op : Nested) : Block World V :=
  (bump 0).bind fun _ => .read fun outer =>
    (isolate (initial outer.total) (inner op 3)).bind fun out =>
      let (exit,updated) := JumpLet.resume op outer out
      .write updated (.done exit)

theorem nested_eq (op : Nested) : Implements (nested op) op.action := by
  intro s
  rw [nested,sequence,bump_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [effect,sequence,isolate_eq,inner,pump_eq (modelY op),JumpLet.completes]
  unfold JumpLet.Nested.action
  dsimp only
  rw [JumpLet.completes];rfl

theorem restoration (op : Nested) (path : Trace (nested op) s r t) :
    t.cell = (s.bump 0).cell ∧ t.total = s.total+2 := by
  obtain ⟨ran,same,count⟩ := JumpLet.scope op s
  have eq := Option.some.inj (((nested_eq op s).symm.trans (trace_iff.mp path)).symm.trans ran)
  rw [show t = (JumpLet.resume op (s.bump 0) (innerResult op s.total)).2 from congrArg Prod.snd eq]
  exact ⟨same,count⟩

end JsProof.Test262.JumpLetComposition
