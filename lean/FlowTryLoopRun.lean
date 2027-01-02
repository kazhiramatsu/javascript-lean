import FlowTryLoopBody
import Test262TryLoopCheck

/-!
Install a fresh parameter frame for the catch clause only.
The finalizer sees the original scope in the store left by the
preceding completion. Loops retain the original head budget of 16.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryLoopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlowComposition (Block Implements)
open TryLoop (Loop Next carry discharge)
open TryLoop (Store Scope Slot Simple Stmt Comparison)
variable {s t : Store} {scope : Scope} {v : Atom} {r : TryFlow.Result Atom}
  {key : Slot} {op : TryLoop.Op} {z : Int} {p : Stmt}

open TryFlowComposition (Handles Cleans)
variable {x y w : Statement} {a b d : TryLoop.Code}

def handler (k : TryLoop.Catch) (c : Statement) (scope : Scope) :
    Option (TryFlowComposition.Catch Store Atom) :=
  match k with
  | .absent => none
  | .clause p => some fun payload => .read fun s =>
    .write {s with caught := s.caught+1} (c (TryLoop.enter p payload scope))

theorem handles (h : Represents y b) (k scope) :
    Handles (handler k y scope) (TryLoop.handler k b scope) := by
  cases k with
  | absent => exact trivial
  | clause p =>
    intro payload s
    exact h (TryLoop.enter p payload scope) {s with caught := s.caught+1}

def finalizer (fin : Bool) (f : Statement) (scope : Scope) : Option (Block Store Atom) :=
  if fin then some (.read fun s => .write {s with finalized := s.finalized+1} (f scope))
  else none

theorem cleans (h : Represents w d) (fin scope) :
    Cleans (finalizer fin w scope) (TryLoop.finallyCode fin d scope) := by
  cases fin with
  | false => exact trivial
  | true => intro s; exact h scope {s with finalized := s.finalized+1}

def protect (body : Statement) (k : TryLoop.Catch) (c : Statement) (fin : Bool)
    (f : Statement) : Statement :=
  fun scope => .read fun s => .write {s with tries := s.tries+1}
    (TryFlowComposition.protect .undef (body scope) (handler k c scope) (finalizer fin f scope))

theorem protect_eq (hx : Represents x a) (hy : Represents y b) (hw : Represents w d)
    (k fin scope s) :
    effect (protect x k y fin w scope) s = TryLoop.protect a k b fin d scope s := by
  rw [protect,effect,effect,TryFlowComposition.protect_eq (hx scope) (handles hy k scope)
    (cleans hw fin scope)]
  rfl

def actions (k : Slot) (limit : Int) (inc : Option Slot) (body : Statement) (scope : Scope) :
    Actions Store Atom where
  test := (integer k).bind fun n => .done (decide (n < limit))
  body := body scope
  update := update inc

theorem models (h : Represents x a) (k limit inc scope) :
    Models (actions k limit inc x scope) (TryLoop.loop k limit inc a scope) := by
  refine ⟨?_,h scope,update_eq inc⟩
  intro s
  dsimp only [actions,TryLoop.loop]
  rw [sequence,integer_eq]
  cases s.integer k <;> rfl

def build : Stmt → Statement
  | .simple leaf => fun scope => simple scope leaf
  | .sequence a b => follow (build a) (build b)
  | .branch ref op v yes => branch ref op v (build yes)
  | .protect a k c fin f => protect (build a) k (build c) fin (build f)
  | .cycle pre k limit inc b => fun scope =>
    pump (actions k limit inc (build b) scope) 16 pre .undef

theorem builds (p : Stmt) : Represents (build p) (TryLoop.compile p) := by
  induction p with
  | simple a => intro scope s;exact simple_eq scope a s
  | sequence a b hx hy => intro scope s;exact follow_eq hx hy scope s
  | branch ref op v yes h => intro scope s;exact branch_eq h ref op v scope s
  | protect a k c fin f hx hy hw => intro scope s;exact protect_eq hx hy hw k fin scope s
  | cycle pre k limit inc b h =>
    intro scope s
    exact pump_eq (models h k limit inc scope) 16 pre .undef s

theorem build_iff : Trace (build p scope) s r t ↔ TryLoop.compile p scope s = some (r,t) := by
  rw [Trace,trace_iff,builds p scope s]

theorem monitored (run : Trace (build p scope) s r t) : s.failed ≤ t.failed :=
  TryLoop.monitored p scope s (r,t) (build_iff.mp run)

theorem reject_prior (run : Trace (build p scope) s r t) (clean : t.failed = 0) : s.failed = 0 :=
  Nat.eq_zero_of_le_zero (clean ▸ monitored run : s.failed ≤ 0)

end JsProof.Test262.TryLoopComposition
