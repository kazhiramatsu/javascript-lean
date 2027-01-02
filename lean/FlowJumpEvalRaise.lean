import FlowJumpRouteLoop
import FlowIfChoiceConditional
import Test262JumpEval

/-!
Entering a direct eval Script discards the enclosing jump targets.
Allocate a fresh realm error after parsing and recording the early
error. Both increments and the sentinel failure are executable code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpEval (enclosing decode invalid entering enterEval exception afterX allocateError Jump)
abbrev World := JumpEval.State
variable {s t : World} {p : Text} {j : Jump} {v : V} {r : TryFlow.Result V}

def perform (caller : JumpEval.Context) (src : Text) : Block World V :=
  fetch (decode src) fun j =>
    insist (invalid j (enterEval caller)) (.read fun s =>
      let (id,h) := allocateError s.world
      .write {s with world := h,attempts := src::s.attempts} (.done (.thrown (.object id))))

theorem perform_eq (caller src) :
    Implements (perform caller src) (JumpEval.perform caller src) := by
  intro s
  rw [perform,Flow.Linear.lookup,JumpEval.perform]
  apply continue_eq
  intro j
  rw [test]; rfl

theorem raised (caller : JumpEval.Context) (parsed : decode p = some j) (s : World) :
    Trace (perform caller p) s (.thrown (exception s)) (entering p s) ∧
    s.world.heap.node (allocateError s.world).1 = none ∧
    (entering p s).world.heap.node (allocateError s.world).1 = some JumpEval.instanceObject :=
  ⟨trace_iff.mpr ((perform_eq caller p s).trans (JumpEval.abort parsed caller s)),
    (JumpEval.fresh s.world).1,(JumpEval.fresh s.world).2.1⟩

def advance (x : Bool) : Block World V :=
  .read fun s =>
    let n := if x then s.x else s.y
    require (n+1 ≤ 2^53)
      (.write (if x then {s with x := n+1} else {s with y := n+1})
        (.done (.normal (some (num n)))))

theorem advance_eq (x : Bool) : Implements (advance x) (JumpEval.advance x) := by
  intro s
  rw [advance,effect,JumpEval.advance]
  unfold Flow.Linear.require
  cases x
  · by_cases h : s.y+1 ≤ 2^53 <;> simp only [Bool.false_eq_true,ite_false,h,ite_true] <;> rfl
  · by_cases h : s.x+1 ≤ 2^53 <;> simp only [ite_true,h,ite_false] <;> rfl

def failure : Block World V :=
  .read fun s =>
    let (i,h) := s.world.fresh .plain {}
    .write {s with world := h,failed := s.failed+1} (.done (.thrown (.object i)))

theorem followed {x y : Block World V} {a b : JumpEval.Action}
    (left : Implements x a) (right : Implements y b) :
    Implements (follow x y) (JumpEval.sequence a b) := by
  intro w
  rw [TryFlowComposition.follow_eq left right,TryFlowComposition.append,JumpEval.sequence]
  apply continue_eq
  rintro ⟨first,t⟩
  cases first with
  | normal slot => cases slot <;> rfl
  | _ => rfl

def body (code : Text) :=
  follow (advance true) (follow (perform enclosing code) (advance false))

theorem body_eq (code : Text) : Implements (body code) (JumpEval.body code) :=
  followed (advance_eq true) (followed (perform_eq enclosing code) (advance_eq false))

def block (code : Text) :=
  follow (JumpRoute.label "LABEL1" (JumpRoute.constant false (body code) 1 false .undef) []) failure

theorem block_eq (code : Text) : Implements (block code) (JumpEval.block code) :=
  followed (JumpRoute.label_run (body_eq code) false 1 false .undef "LABEL1" []) (fun _ => rfl)

end JsProof.Test262.JumpEvalComposition
