import Test262ErmStateRun

/-!
Two independent getter observations and one explicitly awaited value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmState
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmLocal (Resource)
open ResourceEffect.Jobs (seed tick Step)

def approved (p : Program) : Bool := (run p).isSome

structure Execution (p : Program) (v : State) : Prop where
  steps : ∃ f a m n s t u,
    enter caller.world p.first = some f ∧
    ResourceEffect.Jobs.Started f.env (seed f.heap) "stack" a m ∧ a.out = 2 ∧
    prepare p m = some n ∧ Waited f.env n s p ∧
    settle s 1 = some t ∧ second p t = some u ∧ ResourceQueue.Drained u v ∧ Post p v

theorem executed {p v} (ok : run p = some v) : Execution p v := by
  obtain ⟨f,body,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨a,m⟩,begin,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,id,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨n,queued,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨s,awake,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,done,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,again,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,drain,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,post,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨f,a,m,n,s,t,u,body,ResourceEffect.Jobs.started begin,gate.mp id,queued,
    waited awake,done,again,ResourceQueue.drained drain,gate.mp post⟩

def Runs (p : Program) := ∃ v, run p = some v ∧ Execution p v

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some v => exact ⟨v,answer,executed answer⟩
  · rintro ⟨v,h,_⟩; rw [approved,h]; rfl

theorem both_getters {x b y d} (ok : Runs (.getters x b y d)) :
    ∃ h i t j, Reads .async h i "disposed" (flag b) ∧ Reads .async t j "disposed" (flag d) := by
  obtain ⟨_,_,proof⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hit,_,again,_⟩ := proof.steps
  cases hit with
  | getters _ _ _ checked =>
    obtain ⟨i,_,first⟩ := ErmOrder.fetched checked
    obtain ⟨_,_,_,_,_,_,_,_,second,_⟩ := still_open again
    obtain ⟨j,_,last⟩ := ErmOrder.fetched second
    exact ⟨_,i,_,j,first,last⟩

end JsProof.Test262.ErmState
