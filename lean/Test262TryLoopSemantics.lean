import Test262TryLoopStore

/-!
Compile the structured statement fragment compositionally into actions. Protected statements observe the fresh parameter only in catch, then pass the updated store under the original scope to finally. A failed harness check leaves a permanent count even if a later handler suppresses the exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryLoop
open TryFlow (Action Outcome Handler)

abbrev Code := Scope → Action Store Value

inductive Operand where
  | literal (v : Value)
  | read (r : Ref)
  deriving Lean.ToExpr

def Operand.evaluate (scope : Scope) (s : Store) : Operand → Option Value
  | .literal v => some v
  | .read r => r.read scope s

inductive Simple where
  | empty
  | fail
  | message (r : Ref)
  | unbound
  | raise (v : Operand)
  | declare (k : Slot) (z : Int)
  | update (k : Slot) (op : Op) (z : Int)
  | stop
  | next
  deriving Lean.ToExpr

def simple : Simple → Code
  | .empty,_,s => some (.normal none,s)
  | .fail,_,s => some (.thrown .failure,{s with failed := s.failed+1})
  | .message r,scope,s => do
    let v ← r.read scope s
    match v with
    | .text _ | .integer _ => pure (.thrown .failure,{s with failed := s.failed+1})
    | _ => none
  | .unbound,_,s => some (.thrown .reference,s)
  | .raise operand,scope,s => do pure (.thrown (← operand.evaluate scope s),s)
  | .declare k z,_,s => do
    guard (fits z)
    pure (.normal none,s.put k (.integer z))
  | .update k op z,_,s => assign k op z s
  | .stop,_,s => some (.stop none none,s)
  | .next,_,s => some (.next none none,s)

def sequence (a b : Code) : Code := fun scope s => do
  let (e,t) ← a scope s
  match e with
  | .normal none => b scope t
  | .normal (some v) => do pure (TryFlow.restore v (← b scope t))
  | other => pure (other,t)

inductive Comparison where
  | strictEqual
  | strictUnequal
  | textUnequal
  deriving Lean.ToExpr

def compare (x y : Value) : Comparison → Option Bool
  | .strictEqual => some (decide (x = y))
  | .strictUnequal => some (decide (x ≠ y))
  | .textUnequal =>
    match x,y with
    | .text a,.text b => some (decide (a ≠ b))
    | _,_ => none

def branch (r : Ref) (op : Comparison) (v : Value) (yes : Code) : Code := fun scope s => do
  let x ← r.read scope s
  let b ← compare x v op
  let t := {s with compared := s.compared+1}
  if b then pure (TryFlow.restore .undef (← yes scope t))
  else pure (.normal (some .undef),t)

inductive Catch where
  | absent
  | clause (name : Option Parameter)
  deriving Lean.ToExpr

def handler (k : Catch) (c : Code) (scope : Scope) : Option (Handler Store Value) :=
  match k with
  | .absent => none
  | .clause p => some (fun x s =>
    c (enter p x scope) {s with caught := s.caught+1})

def finallyCode (enabled : Bool) (f : Code) (scope : Scope) : Option (Action Store Value) :=
  if enabled then some (fun s => f scope {s with finalized := s.finalized+1})
  else none

def protect (body : Code) (k : Catch) (c : Code) (hasFinal : Bool) (f : Code) : Code :=
  fun scope s =>
    TryFlow.run .undef (body scope) (handler k c scope) (finallyCode hasFinal f scope)
      {s with tries := s.tries+1}

def loop (key : Slot) (limit : Int) (inc : Option Slot) (body : Code)
    (scope : Scope) : Loop Store Value where
  test s := do pure (decide ((← s.integer key) < limit))
  body := body scope
  update := update inc

def cycle (pre : Bool) (key : Slot) (limit : Int) (inc : Option Slot) (body : Code) : Code :=
  fun scope s => (loop key limit inc body scope).run 16 pre .undef s

inductive Stmt where
  | simple (a : Simple)
  | sequence (a b : Stmt)
  | branch (r : Ref) (op : Comparison) (v : Value) (yes : Stmt)
  | protect (body : Stmt) (k : Catch) (c : Stmt) (hasFinal : Bool) (f : Stmt)
  | cycle (pre : Bool) (key : Slot) (limit : Int) (inc : Option Slot) (body : Stmt)
  deriving Lean.ToExpr

def compile : Stmt → Code
  | .simple a => simple a
  | .sequence a b => sequence (compile a) (compile b)
  | .branch r op v a => branch r op v (compile a)
  | .protect a k c fin f => protect (compile a) k (compile c) fin (compile f)
  | .cycle pre k limit inc a => cycle pre k limit inc (compile a)

theorem protect_iff : protect b k c fin f scope s = some out ↔
    TryFlow.Execution .undef (b scope) (handler k c scope) (finallyCode fin f scope)
      {s with tries := s.tries+1} out := TryFlow.run_iff

theorem cycle_iff : cycle pre key limit inc b scope s = some out ↔
    ∃ n, n ≤ 16 ∧ Trace (loop key limit inc b scope) n pre .undef s out :=
  run_iff

theorem skip_right {e : TryFlow.Result Value} (left : a scope s = some (e,t))
    (stop : e.normalExit = false) (b : Code) :
    sequence a b scope s = some (e,t) := by
  unfold sequence
  rw [left]
  cases e <;> first | rfl | cases stop

end JsProof.Test262.TryLoop
