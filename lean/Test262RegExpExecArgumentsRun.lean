import Test262RegExpExecArgumentsObserve

/-! Each helper invocation resets observations and creates a fresh
function on RegExp.prototype. A single iterator keeps its position.
A successful history ends with the completed suspension state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpExecArguments
open Objects
open RegExpActions
open RegExpExec (Phase)
open StringScripts (World)

structure Program where
  input : Input
  slots : Slots
  rows : List Row
  deriving Lean.ToExpr

def start (p : Program) (h : World) : StringFlags.Realm :=
  {p.input.create with heap := reset h p.slots}

def invoke (p : Program) (phase : Phase) (h : World) (x : Row) : Option Reply := do
  let (v,t) ← argument h x.arg
  let method ← install (start p t) (.callback (Closure.mk p.slots v))
  let r ← RegExpActions.next (operations method callback) p.input phase method.realm.heap
  if inspect p.input.subject p.slots x v r then return r
  none

def Invoked (p : Program) (phase : Phase) (h : World) (x : Row) (r : Reply) :=
  ∃ v t method, argument h x.arg = some (v,t) ∧
    Installed (start p t) (.callback (Closure.mk p.slots v)) method ∧
    Returned (operations method callback) p.input phase method.realm.heap r ∧
    Inspected p.input.subject p.slots x v r

theorem invoked (ok : invoke p phase h x = some r) : Invoked p phase h x r := by
  obtain ⟨⟨v,t⟩,argument,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨method,setup,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨reply,resume,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next yes =>
    cases rest
    exact ⟨v,t,method,argument,installed setup,returned resume,inspected (returned resume) yes⟩
  next => cases rest

def run (p : Program) : Phase → World → List Row → Option World
  | phase,h,[] => if phase = .completed then some h else none
  | phase,h,x :: xs => do
    let r ← invoke p phase h x
    run p r.phase r.heap xs

inductive Trace (p : Program) : Phase → World → List Row → World → Prop where
  | nil : Trace p .completed h [] h
  | cons : Invoked p phase h x r → Trace p r.phase r.heap xs t →
      Trace p phase h (x :: xs) t

theorem traced (ok : run p phase h xs = some t) : Trace p phase h xs t := by
  induction xs generalizing phase h with
  | nil => cases phase <;> cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨r,step,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (invoked step) (ih tail)

def check (p : Program) :=
  Strings.allowed p.input.subject && (run p .active p.input.create.heap p.rows).isSome

def Verified (p : Program) :=
  Created p.input ∧ ∃ t, Trace p .active p.input.create.heap p.rows t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨input,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨created input,?_⟩
  cases hit : run p .active p.input.create.heap p.rows with
  | none => rw [hit] at ran;cases ran
  | some t => exact ⟨t,traced hit⟩

end JsProof.Test262.RegExpExecArguments
