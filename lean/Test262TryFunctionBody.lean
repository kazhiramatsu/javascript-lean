import Test262TryFinallyCall
import Test262TryLoopSafety

/-!
Calls execute an attempted block, optional handler and optional cleanup before the function boundary processes the return or throw. An unresolvable return operand produces a reference error before the return record exists. Each successful call result is assigned to the caller's var, while an abrupt call skips the assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFunction
open TryLoop (Store Code Monitored Stmt compile)
open GeneratorMeta (unpack repack)

inductive Instruction where
  | act (p : TryLoop.Simple)
  | give (v : TryLoop.Value)
  deriving Lean.ToExpr

def Instruction.run : Instruction → Code
  | .act p => TryLoop.simple p
  | .give x => fun _ s => some (.returned x,s)

def block : List Instruction → Code
  | [] => TryLoop.simple .empty
  | x::xs => TryLoop.sequence x.run (block xs)

theorem Instruction.safe (a : Instruction) : Monitored a.run := by
  cases a with
  | act => exact TryLoop.monitored_simple _
  | give => intro scope s out hit;cases hit;exact Nat.le_refl _

theorem block_safe (xs : List Instruction) : Monitored (block xs) := by
  induction xs with
  | nil => exact TryLoop.monitored_simple _
  | cons a _ ih => exact TryLoop.monitored_sequence a.safe ih

theorem no_fallthrough (x : TryLoop.Value) (scope : TryLoop.Scope) (s : Store) (xs) :
    block (.give x :: xs) scope s = some (.returned x,s) := rfl

theorem missing_aborts (scope : TryLoop.Scope) (s : Store) (xs) :
    block (.act .unbound :: xs) scope s = some (.thrown .reference,s) := rfl

structure Body where
  attempt : List Instruction
  param : Option TryLoop.Parameter
  rescue : List Instruction
  cleanup : Option (List Instruction)
  fallback : TryLoop.Value
  deriving Lean.ToExpr

def Body.clause (b : Body) : TryLoop.Catch :=
  match b.param with
  | some name => .clause (some name)
  | none => .absent

def Body.handler (b : Body) := TryLoop.handler b.clause (block b.rescue) []

def Body.finish (b : Body) :=
  TryLoop.finallyCode b.cleanup.isSome (block (b.cleanup.getD [])) []

def enter (s : Store) := {s with tries := s.tries + 1}

def Body.invoke (b : Body) (s : Store) :=
  TryFlow.call .undef b.fallback (block b.attempt []) b.handler b.finish (enter s)

def Body.Called (b : Body) (s : Store) :=
  TryFlow.Called .undef b.fallback (block b.attempt []) b.handler b.finish (enter s)

theorem invoke_iff {b : Body} {s answer t} :
    b.invoke s = some (answer,t) ↔ b.Called s answer t := TryFlow.call_iff

theorem Body.Called.preserve {b : Body} {s answer t} (ok : b.Called s answer t) :
    s.failed ≤ t.failed := by
  obtain ⟨_,⟨_,_,body,rescue,cleanup⟩,_⟩ := ok
  have first := block_safe b.attempt [] (enter s) _ body
  have second := TryLoop.handle_failed (k := b.clause) (scope := []) (block_safe b.rescue) rescue
  have third := TryLoop.clean_failed (fin := b.cleanup.isSome) (scope := [])
    (block_safe (b.cleanup.getD [])) cleanup
  exact Nat.le_trans first (Nat.le_trans second third)

def install (index : Nat) (answer : Except TryLoop.Value TryLoop.Value) (t : Store) :
    TryFlow.Outcome Store TryLoop.Value :=
  match answer with
  | .ok x => (.normal none,t.put (.x index) x)
  | .error x => (.thrown x,t)

theorem assigned (i : Nat) (v : TryLoop.Value) (t : Store) :
    (install i (.ok v) t).2.get (.x i) = some v := TryLoop.read_back ..

theorem unassigned (i : Nat) (x : TryLoop.Value) (t : Store) :
    install i (.error x) t = (.thrown x,t) := rfl

theorem post_failed (i : Nat) (a : Except TryLoop.Value TryLoop.Value) (t : Store) :
    (install i a t).2.failed = t.failed := by cases a <;> rfl

end JsProof.Test262.TryFunction
