import FlowClassJoinPrepare

/-! Each bounded iteration appends the separator, reads and converts one
    element, then appends its text. Invalid lengths do not mask abrupt reads. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.JoinSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
open ArrayJoin (Ops)
variable {m : Methods S Q R} {ops : Ops S}

def add (a b : Text) : Code S Q R Text :=
  match ArrayJoin.append a b with
  | some s => .done (.normal s)
  | none => .blocked "invalid string length"

theorem add_iff (a b) : Implements sys (add a b) fun h => do
    return (.normal (← ArrayJoin.append a b),h) := by
  intro h out t
  rw [add]
  cases ArrayJoin.append a b with
  | some => exact Implements.done _
  | none => exact Implements.blocked _

def advance (m : Methods S Q R) (p : ArrayJoin.Plan) (k : Nat) (acc : Text) : Code S Q R Text :=
  match ArrayJoin.lead p k acc with
  | some front => next (read m p.source k) (add front)
  | none => .blocked "invalid separator length"

theorem advance_iff (ok : Models sys m ops) (p k acc) :
    Implements sys (advance m p k acc) (fun h => ArrayJoin.advance ops p h k acc) := by
  intro h out t
  dsimp only
  rw [advance,ArrayJoin.advance]
  cases ArrayJoin.lead p k acc with
  | some front =>
    exact chain (read_iff ok p.source k)
      (g := fun b h => do return (.normal (← ArrayJoin.append front b),h))
      (k := add front) (add_iff front)
  | none => exact Implements.blocked _

def scan (m : Methods S Q R) (p : ArrayJoin.Plan) (k : Nat) (acc : Text) :
    Nat → Code S Q R Text
  | 0 => if k < p.length then .blocked "join budget exhausted" else .done (.normal acc)
  | fuel+1 => if k < p.length then
      next (advance m p k acc) fun b => scan m p (k+1) b fuel
    else .done (.normal acc)

theorem scan_iff (ok : Models sys m ops) (p k acc fuel) :
    Implements sys (scan m p k acc fuel) (fun h => ArrayJoin.scan ops p h k acc fuel) := by
  induction fuel generalizing k acc with
  | zero =>
    intro h out t
    dsimp only
    rw [scan,ArrayJoin.scan]
    by_cases more : k < p.length
    · rw [ite_eq_left more,ite_eq_left more]
      exact Implements.blocked _
    rw [ite_eq_right more,ite_eq_right more]
    exact Implements.done _
  | succ fuel ih =>
    intro h out t
    dsimp only
    rw [scan,ArrayJoin.scan]
    by_cases more : k < p.length
    · rw [ite_eq_left more,ite_eq_left more]
      exact chain (advance_iff ok p k acc)
        (g := fun b h => ArrayJoin.scan ops p h (k+1) b fuel)
        (k := fun b => scan m p (k+1) b fuel) (ih (k+1))
    rw [ite_eq_right more,ite_eq_right more]
    exact Implements.done _

def invoke (m : Methods S Q R) (r sep : Objects.Value) (fuel : Nat) : Code S Q R Text :=
  next (prepare m r sep) fun p => scan m p 0 [] fuel

theorem invoke_iff (ok : Models sys m ops) (r sep fuel) :
    Implements sys (invoke m r sep fuel) (fun h => ArrayJoin.invoke ops h r sep fuel) :=
  chain (prepare_iff ok r sep) fun p => scan_iff ok p 0 [] fuel

theorem trace {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops)
    {r sep fuel h out t} :
    VM.Trace e (VM.start (invoke m r sep fuel) h) (VM.start (.done out) t) ↔
      ∃ cost, ArrayJoin.Executes ops h r sep (out,t) cost ∧ cost ≤ fuel :=
  (Implements.trace (invoke_iff ok r sep fuel)).trans ArrayJoin.invoke_iff

end JsProof.Flow.JoinSchedule
