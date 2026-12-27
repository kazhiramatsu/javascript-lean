import Test262YieldSpread

/-!
An exact per-resume bound for a normal generator execution. Each nested yield contributes one request and each spread contributes another. The outer yield must be reached before this verification profile can succeed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

def pending : List Piece → Nat
  | [] => 1
  | .field .. :: rest => pending rest
  | .spread n :: rest => pending rest + n + 1

def Task.pending : Task → Nat
  | .array _ => 1
  | .object _ rest => YieldSpread.pending rest

def Literal.pending : Literal → Nat
  | .array n => 1 + n + 1
  | .object ps => YieldSpread.pending ps

def Status.remaining (lit : Literal) : Status → Nat
  | .start => lit.pending + 1
  | .waiting n task => task.pending + n + 1
  | .sent => 1
  | .done => 0

theorem Advanced.remaining {i d ps s} (a : Advanced i d ps s) (lit : Literal) :
    s.status.remaining lit = pending ps := by
  induction a with
  | empty | pause => rfl
  | field _ _ ih => exact ih

theorem Advanced.not_done {i d ps s} (a : Advanced i d ps s) : s.done = false := by
  induction a with
  | empty | pause => rfl
  | field _ _ ih => exact ih

theorem Resumed.remaining {lit d v q s} (a : Resumed lit d v q s) :
    s.status.remaining lit = (q.remaining lit).pred := by
  cases a with
  | startArray eq _ => cases eq; rfl
  | startObject eq _ built => cases eq; exact built.remaining _
  | object _ built => exact built.remaining _
  | _ => rfl

theorem Resumed.output {lit d v q s} (a : Resumed lit d v q s) :
    s.done = q.reached := by
  cases a with
  | startObject _ _ built | object _ built => exact built.not_done
  | _ => rfl

theorem Resumed.bound {lit d v q s} (a : Resumed lit d v q s) :
    q.remaining lit ≤ s.status.remaining lit + 1 := by
  rw [a.remaining]
  cases q.remaining lit with
  | zero => exact Nat.zero_le _
  | succ => exact Nat.le_refl _

def State.remaining (s : State) := s.status.remaining s.body.literal

def Command.requests : Command → Nat
  | .next .. => 1
  | _ => 0

def requests : List Command → Nat
  | [] => 0
  | c :: cs => requests cs + c.requests

theorem assign_unchanged {s b x v t} (ok : State.assign s b x v = some t) :
    t.status = s.status ∧ t.body = s.body ∧ t.count = s.count := by
  rw [State.assign] at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  cases b <;> cases ok <;> exact ⟨rfl,rfl,rfl⟩

theorem kept {driver s i t} (ok : Driver.keep s i driver = some t) :
    t.status = s.status ∧ t.body = s.body ∧ t.count = s.count := by
  cases driver with
  | ignore => cases ok; exact ⟨rfl,rfl,rfl⟩
  | save => exact assign_unchanged ok

theorem Step.bound {s c es t} (one : Step s c (es,t)) :
    s.remaining ≤ t.remaining + c.requests := by
  cases one with
  | alias _ saved =>
    obtain ⟨status,body,_⟩ := assign_unchanged saved
    rw [State.remaining,State.remaining,status,body]
    exact Nat.le_refl _
  | test => exact Nat.le_refl _
  | next _ tick saved =>
    obtain ⟨status,body,_⟩ := kept saved
    rw [State.remaining,State.remaining,status,body]
    exact tick.2.2.bound

theorem Ran.bound {s cs es t} (ran : Ran s cs (es,t)) :
    s.remaining ≤ t.remaining + requests cs := by
  induction cs generalizing s es with
  | nil => cases ran; exact Nat.le_refl _
  | cons c cs ih =>
    cases ran with
    | more one tail =>
      rw [requests,← Nat.add_assoc]
      exact Nat.le_trans one.bound (Nat.add_le_add_right (ih tail) _)

theorem prepare_remaining {p s} (ok : Program.prepare p = some s) :
    s.remaining = p.definition.body.literal.pending + 1 := by
  rw [Program.prepare] at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨d,slots⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨b,h⟩,_,ok⟩ := unpack ok
  cases ok; rfl

theorem reached_bound {s : State} (ok : s.status.reached = true) : s.remaining ≤ 1 := by
  rw [State.remaining]
  cases kind : s.status with
  | start | waiting => rw [kind] at ok; cases ok
  | sent => exact Nat.le_refl _
  | done => exact Nat.zero_le _

theorem Evaluated.minimum {p out} (ran : Evaluated p out) :
    p.definition.body.literal.pending ≤ requests p.commands := by
  obtain ⟨ready,_,started,_,final,prep,_,launch,steps,reached,_⟩ := ran
  have original : started.remaining = ready.remaining :=
    by
      have equality := congrArg State.remaining launch.2.1
      exact equality
  have bound := steps.bound
  rw [original,prepare_remaining prep] at bound
  have small : final.remaining ≤ 1 := reached_bound reached
  have enough := Nat.le_trans bound (Nat.add_le_add_right small _)
  rw [Nat.add_comm 1] at enough
  exact Nat.le_of_succ_le_succ enough

theorem minimum {p : Program} (ok : p.check = true) :
    p.definition.body.literal.pending ≤ requests p.commands := by
  obtain ⟨_,ran⟩ := success ok
  exact ran.minimum
end JsProof.Test262.YieldSpread
