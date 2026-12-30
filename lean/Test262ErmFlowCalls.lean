import Test262ErmFlowEntry

/-!
One record is invoked and then awaited at a time. A true sync using has no Await boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmFlow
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


def beginAwait (env : Env) (out : Nat) (x : Ticket) (s : State) : Option State := do
  let (.waitFor id,t) ← ResourceEffect.Jobs.invoke env x.call x.wrapped s | none
  subscribe t id (.dispose out)

theorem waiting {env out x s t} (ok : beginAwait env out x s = some t) :
    ∃ slot u, ResourceEffect.Jobs.invoke env x.call x.wrapped s = some (.waitFor slot,u) ∧
      subscribe u slot (.dispose out) = some t := by
  obtain ⟨⟨r,u⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
  cases r <;> try cases rest; done
  exact ⟨_,u,call,rest⟩

def ordinary (env : Env) (x : Ticket) (s : State) : Option State := do
  guard (x.wrapped = false)
  let (.ok .undef,u) ← ResourceEffect.sync env x.call s.world | none
  pure {s with world := u}

theorem synchronous {env x s t} (ok : ordinary env x s = some t) :
    x.wrapped = false ∧ ResourceEffect.sync env x.call s.world = some (.ok .undef,t.world) ∧
    t = {s with world := t.world} := by
  obtain ⟨_,unwrapped,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,u⟩,call,last⟩ := Assign.bind_some_iff.mp rest
  cases r with
  | error => cases last
  | ok v =>
    cases v <;> try cases last; done
    rename_i a
    cases a <;> cases last
    exact ⟨gate.mp unwrapped,call,rfl⟩

def first (form : Form) (a : Scope) : Option State := do
  match form.hint with
  | .sync =>
    let t ← ordinary a.env a.y a.s
    beginAwait a.env form.output a.x t
  | .async => beginAwait a.env form.output a.y a.s

def remaining (form : Form) (a : Scope) (s : State) : Option State := do
  let t ← returned s (.dispose form.output)
  match form.hint with
  | .sync => pure t
  | .async =>
    let u ← beginAwait a.env form.output a.x t
    returned u (.dispose form.output)

inductive Called (form : Form) (a : Scope) (start q t : State) : Prop where
  | direct : form.hint = .async → beginAwait a.env form.output a.y a.s = some start →
      fire q (.dispose form.output) = some (success,u) →
      beginAwait a.env form.output a.x u = some v →
      fire v (.dispose form.output) = some (success,t) → Called form a start q t
  | mixed : form.hint = .sync → ordinary a.env a.y a.s = some v →
      beginAwait a.env form.output a.x v = some start →
      fire q (.dispose form.output) = some (success,t) → Called form a start q t

theorem called {form a start q t} (begin : first form a = some start)
    (finish : remaining form a q = some t) : Called form a start q t := by
  obtain ⟨u,resume,rest⟩ := Assign.bind_some_iff.mp finish
  rw [first] at begin
  cases k : form.hint with
  | sync =>
    rw [k] at begin rest
    obtain ⟨v,ordinary,wait⟩ := Assign.bind_some_iff.mp begin
    cases rest
    exact .mixed k ordinary wait (ErmState.fulfilled resume)
  | async =>
    rw [k] at begin rest
    obtain ⟨v,wait,finish⟩ := Assign.bind_some_iff.mp rest
    exact .direct k begin (ErmState.fulfilled resume) wait (ErmState.fulfilled finish)

def compare (p : Program) (env : Env) (s : State) : Option State := do
  let f ← ResourceEffect.compare ⟨env,s.world⟩ false "disposed" (values p.expected)
  return {s with world := f.heap}

theorem observed {p env s t} (ok : compare p env s = some t) :
    ∃ f, ResourceEffect.compare ⟨env,s.world⟩ false "disposed" (values p.expected) = some f ∧
      t = {s with world := f.heap} := by
  obtain ⟨f,read,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨f,read,rfl⟩

end JsProof.Test262.ErmFlow
