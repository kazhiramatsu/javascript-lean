import Test262UsingRun
import Test262ResourceEffectStep

/-!
Run Script globals or a fresh async callback scope. Use only the ordinary declaration and assertion paths of ResourceEffect. Allocate the result capability of asyncTest's argument before any user operation, and finish it after the last assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open ResourceEffect (Op Trace)
open ResourceQueue (promise settle subscribe)

def hint (a : Bool) : Family := if a then .async else .sync

def makeProgram (a : Bool) (ops : List ResourceEffect.Op) : ResourceEffect.Program :=
  ⟨hint a,a,ops⟩

def begin (a : Bool) (ops : List ResourceEffect.Op) : Option Frame := do
  let m ← ResourceEffect.initial (makeProgram a ops)
  let start := if a then {m with heap:=(ResourcePromise.fresh 11 m.heap).2} else m
  ResourceEffect.run ops start

def Created (a : Bool) (ops : List ResourceEffect.Op) (f : Frame) : Prop :=
  ∃ m, ResourceEffect.initial (makeProgram a ops) = some m ∧
    Trace ops (if a then {m with heap:=(ResourcePromise.fresh 11 m.heap).2} else m) f

theorem created {a ops f} (h : begin a ops = some f) : Created a ops f := by
  obtain ⟨m,one,rest⟩ := unpack h
  exact ⟨m,one,ResourceEffect.executed rest⟩

def finish (h : World) : Option ResourceQueue.State := do
  let s ← subscribe {world:=h} 0 .observe
  let t ← settle s 0
  ResourceQueue.run 1 t

def success (a : Bool) (h : World) : Bool :=
  if a then (finish h).any fun u =>
    decide (u.executed = [.observe]) && decide (u.finished = some ResourcePromise.success) &&
    u.jobs.queue.isEmpty && u.jobs.unhandled.isEmpty
  else true

def Succeeded (a : Bool) (h : World) : Prop :=
  if a then ∃ s t u, subscribe {world:=h} 0 .observe = some s ∧
    settle s 0 = some t ∧ ResourceQueue.Drained t u ∧
    u.executed = [.observe] ∧ u.finished = some ResourcePromise.success ∧
    u.jobs.queue = [] ∧ u.jobs.unhandled = []
  else True

theorem succeeded {a h} (ok : success a h = true) : Succeeded a h := by
  cases a
  · exact True.intro
  · cases b : finish h with
    | none => rw [success,b] at ok; cases ok
    | some u =>
      rw [success,b,ite_eq_left rfl] at ok
      dsimp only [Option.any] at ok
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        decide_eq_true_eq] at ok
      obtain ⟨s,listen,rest⟩ := unpack b
      obtain ⟨t,settled,ran⟩ := unpack rest
      exact ⟨_,_,_,listen,settled,ResourceQueue.drained ran,ok.1.1.1,ok.1.1.2,
        List.isEmpty_iff.mp ok.1.2,List.isEmpty_iff.mp ok.2⟩

end JsProof.Test262.UsingOrder
