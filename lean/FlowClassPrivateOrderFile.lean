import FlowClassPrivateOrderObserve
import Test262ClassPrivateOrder

/-! A single VM trace spans class setup, assignment and observation.
    The intermediate heap is preserved even on an abrupt completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}

variable {p : Program} {strict : Bool}

def compile (p : Program) : Classes.StampFlow.Task Unit :=
  (Classes.StampFlow.body (setup p.subject)).bind fun target =>
  (attempt p.subject target).bind fun out =>
  Classes.StampFlow.body (observe target out p.expected)

def Eval {α : Type} (op : Classes.StampFlow.Task α) (h : World) (result : α) (t : World) :=
  Flow.VM.Trace Classes.StampFlow.expand (Flow.VM.start op (frame h))
    (Flow.VM.start (.done result) (frame t))

def Execution (p : Program) (t : World) := Eval (compile p) initial () t

theorem execution_iff : Execution p t ↔ Passed strict p t := by
  rw [Execution,Eval,Flow.VM.execution_iff,compile,Classes.StampFlow.body_bind]
  constructor
  · rintro ⟨_,_,setup,more⟩
    have entered := enter_iff.mp setup
    obtain ⟨_,_,ran,last⟩ := Runs.bind_iff.mp more
    obtain ⟨_,done,rfl⟩ := (attempt_iff entered).mp ran
    exact ⟨_,_,_,entered,done,observe_iff.mp (lifted.mp last)⟩
  · rintro ⟨_,_,⟨_,_⟩,entered,done,seen⟩
    exact ⟨_,_,enter_iff.mpr entered,Runs.bind_iff.mpr
      ⟨_,_,(attempt_iff entered).mpr ⟨_,done,rfl⟩,lifted.mpr (observe_iff.mpr seen)⟩⟩

theorem cut : Execution p t ↔
    ∃ target u out w,
      Eval (Classes.StampFlow.body (setup p.subject)) initial target u ∧
      Eval (attempt p.subject target) u out w ∧
      Eval (Classes.StampFlow.body (observe target out p.expected)) w () t := by
  constructor
  · intro run
    obtain ⟨_,_,⟨_,_⟩,entered,done,seen⟩ := (execution_iff (strict := false)).mp run
    exact ⟨_,_,_,_,Flow.VM.execution_iff.mpr (lifted.mpr (enter_iff.mpr entered)),
      Flow.VM.execution_iff.mpr ((attempt_iff entered).mpr ⟨_,done,rfl⟩),
      Flow.VM.execution_iff.mpr (lifted.mpr (observe_iff.mpr seen))⟩
  · rintro ⟨_,_,_,_,entered,ran,seen⟩
    exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨_,_,Flow.VM.execution_iff.mp entered,Runs.bind_iff.mpr
        ⟨_,_,Flow.VM.execution_iff.mp ran,Flow.VM.execution_iff.mp seen⟩⟩)

theorem unique (one : Execution p h) (two : Execution p t) : h = t :=
  congrArg Classes.Stamp.World.heap
    ((Flow.VM.execution_iff.mp one).deterministic (Flow.VM.execution_iff.mp two)).2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Execution p h

theorem pass_iff {effective} : Pass strict effective ↔ ClassPrivateOrder.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ran⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mp ran⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mpr ok⟩

end JsProof.Test262.ClassPrivateOrder.OrderFlow
