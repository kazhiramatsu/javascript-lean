import Test262ErmYieldStart

/-!
Reenter the generator and start disposal synchronously. The caller pushes before it awaits the completion request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmYield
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


open ErmFlow (acquire Registered registered)
open AsyncGeneratorBrand (Phase validate empty_brand)
open IteratorResult (create Created created)

def second (p : Program) (a : Pause) : Option (ObjectId × State) := do
  let (g,i,t) ← next a.gen a.state
  let u ← ErmFlow.beginAwait a.env i a.ticket t
  guard (ErmFlow.dense a.env [p.resource.pushed] u = some ())
  let h ← ResourceEffect.Log.push a.env u.world "disposed" (num p.caller)
  let b ← subscribe {u with world := h} i (.collect 1 1)
  let c ← returned b (.dispose i)
  let (_,j,d) ← answer g .undef true c
  let z ← receive d (.collect 1 1) j
  pure (j,z)

def Resumed (p : Program) (a : Pause) (j : ObjectId) (z : State) : Prop :=
  ∃ g i t u h b c d,
    next a.gen a.state = some (g,i,t) ∧
    ErmFlow.beginAwait a.env i a.ticket t = some u ∧
    ErmFlow.dense a.env [p.resource.pushed] u = some () ∧
    ResourceEffect.Log.push a.env u.world "disposed" (num p.caller) = some h ∧
    subscribe {u with world := h} i (.collect 1 1) = some b ∧
    fire b (.dispose i) = some (success,c) ∧
    Answered g .undef true c ⟨.completed,[]⟩ j d ∧
    fire d (.collect 1 1) = some (delivered j,z)

theorem resumed {p a j z} (ok : second p a = some (j,z)) : Resumed p a j z := by
  obtain ⟨⟨g,i,t⟩,req,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,suspend,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,during,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨h,write,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,listen,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,dispose,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨gen,id,d⟩,complete,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨s,wake,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have finish := answered complete
  obtain ⟨_,_,_,_,_,_,phase⟩ := finish
  subst gen
  exact ⟨g,i,t,u,h,b,c,d,req,suspend,gate.mp during,write,listen,ErmState.fulfilled dispose,
    answered complete,received wake⟩

def observe (p : Program) (env : Env) (j : ObjectId) (s : State) : Option State := do
  guard (load .async s.world j "value" = some .undef)
  guard (load .async s.world j "done" = some (flag p.done))
  let t ← settle s 1
  let u ← returned t (.complete 0)
  let z ← compare p.after env u
  ErmAbrupt.done z

def Observed (p : Program) (env : Env) (j : ObjectId) (s t : State) : Prop :=
  Reads .async s.world j "value" .undef ∧ Reads .async s.world j "done" (flag p.done) ∧
    ∃ a b c d, settle s 1 = some a ∧ fire a (.complete 0) = some (success,b) ∧
      compare p.after env b = some c ∧ settle c 0 = some d ∧ ResourceQueue.Executes d t ∧
      ErmAbrupt.Clean t

theorem observed {p env j s t} (ok : observe p env j s = some t) : Observed p env j s t := by
  obtain ⟨_,value,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,done,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,settled,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,wake,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,seen,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨d,outer,signal,clean⟩ := ErmAbrupt.completed rest
  exact ⟨load_iff.mp (gate.mp value),load_iff.mp (gate.mp done),
    a,b,c,d,settled,ErmState.fulfilled wake,seen,outer,signal,clean⟩

end JsProof.Test262.ErmYield
