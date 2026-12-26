
import Test262Assert

/-!
ECMA-262 (16th edition), §§9.5.5, 27.2.1, 27.2.2, 27.2.5.4.
A single pristine realm with ordinary, non-thenable data and native promises.
Reaction payloads are generic. Jobs, including await resumptions, enter one
FIFO in registration order. Pending resolution with a promise (which would
require thenable assimilation) fails closed. An ignored later call to a
settled capability does not inspect its argument.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async
open Values

inductive Value where
  | scalar (v : Datum)
  | object (id : Nat)
  | testError (id : Nat)
  | promise (id : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Value.truth : Value → Bool
  | .scalar v => v.truth
  | _ => true

def Value.same : Value → Value → Bool
  | .scalar x, .scalar y => Harness.same x y
  | a, b => decide (a = b)

theorem Value.same_iff (a b : Value) : a.same b = true ↔ a = b := by
  cases a <;> cases b <;> simp [Value.same, Harness.same_iff]

inductive Outcome where
  | fulfilled (v : Value)
  | rejected (e : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

def Outcome.supported : Outcome → Bool
  | .fulfilled (.promise _) => false
  | _ => true

def Outcome.isRejection : Outcome → Bool
  | .rejected _ => true
  | _ => false

inductive Promise (α : Type) where
  | pending (subscribers : List α)
  | settled (result : Outcome)
  deriving Repr

abbrev Job (α : Type) := α × Outcome

structure State (α : Type) where
  fresh : Nat := 0
  table : List (Nat × Promise α) := []
  queue : List (Job α) := []
  -- HostPromiseRejectionTracker: track rejections with no current subscriber.
  unhandled : List Nat := []
  deriving Repr

variable {α : Type}

private def findId (id : Nat) : List (Nat × Promise α) → Option (Promise α)
  | [] => none
  | (k,p) :: rest => if k = id then some p else findId id rest

def State.lookup (s : State α) (id : Nat) : Option (Promise α) :=
  findId id s.table

def State.put (s : State α) (id : Nat) (p : Promise α) : State α :=
  { s with table := (id,p) :: s.table }

theorem State.put_here (s : State α) (id : Nat) (p : Promise α) :
    (s.put id p).lookup id = some p := by
  change findId id ((id,p) :: s.table) = _
  rw [findId, ite_eq_left rfl]

theorem State.put_other (s : State α) (id other : Nat) (p : Promise α)
    (ne : id ≠ other) : (s.put id p).lookup other = s.lookup other := by
  change findId other ((id,p) :: s.table) = _
  rw [findId, ite_eq_right ne]
  rfl

def State.alloc (s : State α) : State α :=
  { (s.put s.fresh (.pending [])) with fresh := s.fresh + 1 }

theorem State.allocated (s : State α) : s.alloc.lookup s.fresh = some (.pending []) :=
  s.put_here _ _

theorem State.alloc_preserves (s : State α) (id : Nat) (old : id < s.fresh) :
    s.alloc.lookup id = s.lookup id :=
  s.put_other _ _ _ (Nat.ne_of_gt old)

def State.subscribe (s : State α) (id : Nat) (k : α) : Option (State α) := do
  match ← s.lookup id with
  | .pending ks => return s.put id (.pending (ks ++ [k]))
  | .settled r =>
    return { s with queue := s.queue ++ [(k,r)], unhandled := s.unhandled.erase id }

def jobs (ks : List α) (r : Outcome) : List (Job α) := ks.map (fun k => (k,r))

def State.notify (s : State α) (id : Nat) (ks : List α) (r : Outcome) : State α :=
  { (s.put id (.settled r)) with
    queue := s.queue ++ jobs ks r
    unhandled := if r.isRejection && ks.isEmpty then id :: s.unhandled else s.unhandled }

def State.settle (s : State α) (id : Nat) (r : Outcome) : Option (State α) := do
  match ← s.lookup id with
  | .settled _ => return s
  | .pending ks =>
    guard r.supported
    return s.notify id ks r

theorem State.subscribe_pending {s : State α} {id : Nat} {ks : List α}
    (pending : s.lookup id = some (.pending ks)) (k : α) :
    s.subscribe id k = some (s.put id (.pending (ks ++ [k]))) := by
  unfold subscribe
  rw [pending]
  rfl

theorem State.subscribe_settled {s : State α} {id : Nat} {r : Outcome}
    (settled : s.lookup id = some (.settled r)) (k : α) :
    s.subscribe id k = some { s with queue := s.queue ++ [(k,r)], unhandled := s.unhandled.erase id } := by
  unfold subscribe
  rw [settled]
  rfl

theorem State.settle_pending {s : State α} {id : Nat} {ks : List α}
    (pending : s.lookup id = some (.pending ks)) (r : Outcome) (ok : r.supported = true) :
    s.settle id r = some (s.notify id ks r) := by
  unfold settle
  rw [pending]
  change (guard (r.supported = true) >>= fun _ => some (s.notify id ks r)) = _
  rw [ok]
  rfl

theorem State.settle_ignored {s : State α} {id : Nat} {r : Outcome}
    (settled : s.lookup id = some (.settled r)) (later : Outcome) :
    s.settle id later = some s := by
  unfold settle
  rw [settled]
  rfl

theorem State.settle_once {s : State α} {id : Nat} {ks : List α}
    (pending : s.lookup id = some (.pending ks)) (first : Outcome)
    (ok : first.supported = true) (later : Outcome) :
    (s.settle id first >>= fun s' => s'.settle id later) = some (s.notify id ks first) := by
  rw [settle_pending pending first ok]
  exact settle_ignored (s := s.notify id ks first) (id := id) (r := first)
    (s.put_here _ _) later

theorem State.notify_preserves (s : State α) (id other : Nat) (ks : List α)
    (r : Outcome) (ne : id ≠ other) :
    (s.notify id ks r).lookup other = s.lookup other :=
  s.put_other _ _ _ ne

theorem State.fifo {s : State α} {id : Nat} {ks : List α}
    (pending : s.lookup id = some (.pending ks)) (k : α)
    (r : Outcome) (ok : r.supported = true) :
    ((s.subscribe id k >>= fun s' => s'.settle id r).map State.queue) =
      some (s.queue ++ jobs ks r ++ [(k,r)]) := by
  rw [subscribe_pending pending k]
  let next := s.put id (.pending (ks ++ [k]))
  change (next.settle id r).map State.queue = _
  rw [settle_pending (s.put_here id (.pending (ks ++ [k]))) r ok]
  simp [notify, jobs, put, List.append_assoc]

theorem State.no_inline {s s' : State α} {id : Nat} {k : α}
    (step : s.subscribe id k = some s') :
    s'.queue = s.queue ∨ ∃ r, s'.queue = s.queue ++ [(k,r)] := by
  cases h : s.lookup id with
  | none => unfold subscribe at step; rw [h] at step; cases step
  | some p =>
    cases p with
    | pending ks => rw [subscribe_pending h k] at step; cases step; exact .inl rfl
    | settled r => rw [subscribe_settled h k] at step; cases step; exact .inr ⟨r,rfl⟩

end JsProof.Test262.Async
