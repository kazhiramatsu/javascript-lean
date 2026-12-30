import Test262ErmDiscardStack

/-!
The lexical resource is registered after the first await. Both return the retained, still pending native promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmDiscard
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
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmOrder (Method)


open ErmFlow (acquire registered)
open ResourceStack (plain makeFunction native callable)
open ResourceEffect.Jobs (invoke ready react)

def lexical (p : Program) (held : ObjectId) (env : Env) (s : State) : Option State := do
  let t ← ResourceEffect.Log.push env s.world "disposed" (num p.stack)
  let (x,f) ← acquire ⟨env,t⟩ "x" .async (literal held)
  let u ← ResourceEffect.Log.push f.env f.heap "disposed" (num p.block)
  let z ← close f.env x held 1 {s with world := u}
  let a ← returned z (.dispose 1)
  let b ← settle a 1
  returned b (.complete 0)

def Lexical (p : Program) (held : ObjectId) (env : Env) (s t : State) : Prop :=
  ∃ h x f u z a b,
    ResourceEffect.Log.push env s.world "disposed" (num p.stack) = some h ∧
    ErmFlow.Registered ⟨env,h⟩ "x" .async (literal held) x f ∧
    ResourceEffect.Log.push f.env f.heap "disposed" (num p.block) = some u ∧
    Closed f.env x held 1 {s with world := u} z ∧
    fire z (.dispose 1) = some (success,a) ∧ settle a 1 = some b ∧
    fire b (.complete 0) = some (success,t)

theorem lexical_exit {p held env s t} (ok : lexical p held env s = some t) :
    Lexical p held env s t := by
  obtain ⟨h,pushed,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,f⟩,reg,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,write,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,exit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,finish,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨h,x,f,u,z,a,b,pushed,registered reg,write,closed exit,ErmState.fulfilled one,
    finish,ErmState.fulfilled last⟩

def order : List Task := [.dispose 3,.complete 1,.dispose 1,.complete 0,.observe]

def run (p : Program) : Option State := do
  let (method,f) ← setup
  let (i,t) ← bind method f
  let (env,s) ← release i t
  let a ← lexical p i env s
  let y ← ResourceEffect.compare ⟨env,a.world⟩ false "disposed" (ErmFlow.values p.expected)
  let z ← ErmAbrupt.done {a with world := y.heap}
  guard (Pending i z.world)
  guard (z.executed = order)
  pure z

def Execution (p : Program) (z : State) : Prop :=
  ∃ method f i t env s a y, setup = some (method,f) ∧ Bound method f i t ∧
    Released i t env s ∧ Lexical p i env s a ∧
    ResourceEffect.compare ⟨env,a.world⟩ false "disposed" (ErmFlow.values p.expected) = some y ∧
    ErmAbrupt.done {a with world := y.heap} = some z ∧
    Pending i z.world ∧ z.executed = order ∧ ErmAbrupt.Clean z

theorem executed {p z} (ok : run p = some z) : Execution p z := by
  rw [run] at ok
  obtain ⟨⟨method,f⟩,start,rest⟩ := (Assign.bind_some_iff (x := setup)).mp ok
  obtain ⟨⟨i,t⟩,boundTo,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨env,s⟩,stack,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,block,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨y,seen,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,complete,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,pend,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,seq,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨_,_,_,clean⟩ := ErmAbrupt.completed complete
  exact ⟨method,f,i,t,env,s,a,y,start,bound boundTo,released stack,lexical_exit block,
    seen,complete,gate.mp pend,gate.mp seq,clean⟩

def Runs (p : Program) := ∃ s, run p = some s ∧ Execution p s
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s => exact ⟨s,answer,executed answer⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

theorem completed_without_settling {p : Program} (ok : Runs p) :
    ∃ i s, run p = some s ∧ ResourcePromise.receipt i s.world = some (.pending []) ∧
      s.finished = some success ∧ s.jobs.queue = [] ∧ s.executed = order := by
  obtain ⟨s,result,_,_,i,_,_,_,_,_,_,_,_,_,_,_,pend,seq,clean⟩ := ok
  exact ⟨i,s,result,pend,clean.2.2.1,clean.1,seq⟩

end JsProof.Test262.ErmDiscard
