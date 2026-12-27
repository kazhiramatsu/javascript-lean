import Test262ForOfProtocol

/-!
One step is one invocation of the cached next method followed by
the result check, head binding and body, with closure on early exit.
The state type includes the receiver and every mutable location visible
to this fragment. Exhaustion of the implementation budget returns none.
A finite execution has an exact minimum budget and a unique final state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
inductive Pull where
  | done
  | item (v : Scalar)
  | failed (reason : Fault)
  deriving DecidableEq, Lean.ToExpr

inductive Cause where
  | exhausted
  | protocol (reason : Fault)
  | closed (pending : Exit)
  deriving DecidableEq, Lean.ToExpr

structure Final (S : Type) where
  why : Cause
  exit : Exit
  state : S
  deriving DecidableEq

inductive Progress (S : Type) where
  | halt (answer : Final S)
  | more (prior : Scalar) (state : S)
  deriving DecidableEq

/-- The body contains the head assignment and evaluation of the
statement. Clients below use simple fresh var bindings. -/
structure Engine (S : Type) where
  pull : S → Pull × S
  body : Scalar → S → Exit × S
  cleanup : Cleanup S

variable {S : Type}

def Engine.after (m : Engine S) (labels : List String) (current : Scalar)
    (e : Exit) (s : S) : Progress S :=
  if e.continues labels then .more (e.carried current) s
  else
    let pending := e.fill (some current)
    let (exit,last) := m.cleanup.close pending s
    .halt ⟨.closed pending,exit,last⟩

def Engine.step (m : Engine S) (labels : List String) (current : Scalar)
    (s : S) : Progress S :=
  match m.pull s with
  | (.done,t) => .halt ⟨.exhausted,.normal (some current),t⟩
  | (.failed e,t) => .halt ⟨.protocol e,.raised e,t⟩
  | (.item value,t) =>
    let (e,u) := m.body value t
    m.after labels current e u

def pump (m : Engine S) (labels : List String) : Nat → Scalar → S → Option (Final S)
  | 0,_,_ => none
  | n+1,v,s =>
    match m.step labels v s with
    | .halt result => some result
    | .more w t => pump m labels n w t

inductive Execution (m : Engine S) (labels : List String) :
    Nat → Scalar → S → Final S → Prop
  | halt : m.step labels v s = .halt r → Execution m labels 1 v s r
  | more : m.step labels v s = .more w t → Execution m labels n w t r →
      Execution m labels (n+1) v s r

variable {m : Engine S} {labels : List String} {n : Nat} {v : Scalar} {s : S} {r : Final S}

theorem Execution.replay (h : Execution m labels n v s r) {budget : Nat}
    (ok : n ≤ budget) : pump m labels budget v s = some r := by
  induction h generalizing budget with
  | halt stop =>
    cases budget with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ok)
    | succ k => rw [pump,stop]
  | more step _ ih =>
    cases budget with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ok)
    | succ k =>
      rw [pump,step]
      exact ih (Nat.le_of_succ_le_succ ok)

theorem sound (h : pump m labels n v s = some r) :
    ∃ count, count ≤ n ∧ Execution m labels count v s r := by
  induction n generalizing v s with
  | zero => cases h
  | succ n ih =>
    rw [pump] at h
    cases step : m.step labels v s with
    | halt answer =>
      rw [step] at h
      cases h
      exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),.halt step⟩
    | more w t =>
      rw [step] at h
      obtain ⟨count,bound,history⟩ := ih (v := w) (s := t) h
      exact ⟨count+1,Nat.succ_le_succ bound,.more step history⟩

theorem pump_iff :
    pump m labels n v s = some r ↔
      ∃ count, count ≤ n ∧ Execution m labels count v s r :=
  ⟨sound,fun ⟨_,le,h⟩ => h.replay le⟩

theorem stable {n' : Nat} (h : pump m labels n v s = some r)
    (more : n ≤ n') : pump m labels n' v s = some r := by
  obtain ⟨_,le,h⟩ := sound h
  exact h.replay (Nat.le_trans le more)

theorem Execution.unique {k : Nat} {other : Final S}
    (x : Execution m labels n v s r) (y : Execution m labels k v s other) :
    n = k ∧ r = other := by
  induction x generalizing k other with
  | halt a =>
    cases y with
    | halt b => cases a.symm.trans b; exact ⟨rfl,rfl⟩
    | more b _ => cases a.symm.trans b
  | more a _ ih =>
    cases y with
    | halt b => cases a.symm.trans b
    | more b cont =>
      cases a.symm.trans b
      obtain ⟨size,result⟩ := ih cont
      exact ⟨congrArg Nat.succ size,result⟩

theorem Execution.exact {budget : Nat} (x : Execution m labels n v s r) :
    pump m labels budget v s = some r ↔ n ≤ budget := by
  refine ⟨?_,x.replay⟩
  intro h
  obtain ⟨_,le,y⟩ := sound h
  rw [(x.unique y).1]
  exact le

end JsProof.Test262.ForOf
