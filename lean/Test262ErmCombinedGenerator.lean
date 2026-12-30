import Test262ErmCombinedYield

/-!
Normal resumption with no argument exits the lexical scope and creates a second result, distinct from the suspended result. The user push occurs only after the second call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmCombined
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFlow (acquire Registered registered)
open ResourceEffect (callback ref)
open UsingRun (Ticket)
open ErmLoop (Header Atom)
open ErmSync (log compare)


open IteratorResult (Created create created)

def finish (p : Paused) : Option (Generator.Phase × ObjectId × World) := do
  let .executing ← resume p.iterator p.heap .suspendedYield | none
  let t ← release p.env [p.ticket] .undef p.heap
  pure (.completed,create t 0 .undef true)

def Finished (p : Paused) (r : ObjectId) (t : World) : Prop :=
  resume p.iterator p.heap .suspendedYield = some .executing ∧
  ∃ u, Released p.env [p.ticket] .undef p.heap u ∧ Created u 0 .undef true r t

theorem finished {p r t} (ok : finish p = some (.completed,r,t)) : Finished p r t := by
  obtain ⟨phase,entered,rest⟩ := Assign.bind_some_iff.mp ok
  cases phase <;> try cases rest; done
  obtain ⟨u,close,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨entered,u,released close,created _ _ _ _⟩

def generator (p : Adjacent) (h : World) : Option World := do
  let f ← start ["x"] h
  let s ← pause p.method f
  let (.completed,r,t) ← finish s | none
  guard (s.result ≠ r)
  let u ← ResourceEffect.Log.push s.env t "disposed" (num p.pushed)
  compare s.env u p.expected

def Generated (p : Adjacent) (h z : World) : Prop :=
  ∃ f s r t u, start ["x"] h = some f ∧ Yielded p.method f s ∧
    Generator.Scope.trace (some (saved s.ticket)) [.suspendYield,.leave] = some ([s.ticket.call],none) ∧
    Finished s r t ∧ s.result ≠ r ∧
    ResourceEffect.Log.push s.env t "disposed" (num p.pushed) = some u ∧
    compare s.env u p.expected = some z

theorem generated {p h z} (ok : generator p h = some z) : Generated p h z := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,begin,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨phase,r,t⟩,finish,rest⟩ := Assign.bind_some_iff.mp rest
  cases phase <;> try cases rest; done
  obtain ⟨_,diff,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,push,last⟩ := Assign.bind_some_iff.mp rest
  have first := yielded begin
  have call := (once first.direct [.suspendYield] [] (by decide)).2
  exact ⟨f,s,r,t,u,init,first,call,finished finish,gate.mp diff,push,last⟩

theorem completed_not_reentered (g : Iterator) (h : World) :
    resume g h .completed ≠ some .executing := by
  intro ok
  exact (running ok).2.2 rfl

end JsProof.Test262.ErmCombined
