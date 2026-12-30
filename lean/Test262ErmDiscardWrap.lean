import Test262ErmDiscardPrelude

/-!
Both registration sites capture the same lexical promise. Discarding its returned value is independent of the completion of the wrapper.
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

def result (held : ObjectId) : ResourceEffect.Code := ⟨false,.result (.object held)⟩

def literal (held : ObjectId) : ResourceEffect.Literal :=
  ⟨none,[.method .sync (result held)]⟩

def inspect (env : Env) (x : Ticket) (held : ObjectId) (s : State) : Option Unit := do
  guard (Pending held s.world)
  guard (ResourceEffect.ref env s.world "neverResolves" = some held)
  guard (x.wrapped = true)
  let ⟨false,.result (.object j)⟩ ← callback env s.world x.target | none
  guard (j = held)

theorem inspected {env x held s} (ok : inspect env x held s = some ()) :
    Pending held s.world ∧ ResourceEffect.ref env s.world "neverResolves" = some held ∧
    x.wrapped = true ∧ callback env s.world x.call.fn = some (result held) := by
  obtain ⟨_,pend,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,binding,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,wrapped,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨async,b⟩,code,last⟩ := Assign.bind_some_iff.mp rest
  cases async <;> cases b <;> try cases last; done
  rename_i v
  cases v <;> try cases last; done
  rw [gate.mp last] at code
  exact ⟨gate.mp pend,gate.mp binding,gate.mp wrapped,code⟩

/-- A sync method returning a pending promise does not subscribe to it.
    The wrapper instead settles its own fresh promise with undefined. -/
theorem discard {env x held s} (ok : inspect env x held s = some ()) :
    invoke env x.call x.wrapped s =
      ready (some (promise s).1) (promise s).2 (.ok .undef) := by
  obtain ⟨_,_,wrap,body⟩ := inspected ok
  rw [invoke,body,wrap]
  rfl

def close (env : Env) (x : Ticket) (held : ObjectId) (out : Nat) (s : State) :
    Option State := do
  inspect env x held s
  let t ← ErmFlow.beginAwait env out x s
  guard (Pending held t.world)
  pure t

def Closed (env : Env) (x : Ticket) (held : ObjectId) (out : Nat) (s t : State) : Prop :=
  inspect env x held s = some () ∧ Pending held s.world ∧ Pending held t.world ∧
  ∃ id u, ready (some (promise s).1) (promise s).2 (.ok .undef) = some (.waitFor id,u) ∧
    subscribe u id (.dispose out) = some t

theorem closed {env x held out s t} (ok : close env x held out s = some t) :
    Closed env x held out s t := by
  obtain ⟨⟨⟩,check,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,wait,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,still,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨id,v,call,react⟩ := ErmFlow.waiting wait
  rw [discard check] at call
  exact ⟨check,(inspected check).1,gate.mp still,id,v,call,react⟩

end JsProof.Test262.ErmDiscard
