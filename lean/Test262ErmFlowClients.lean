import Test262ErmFlowCalls

/-!
Awaited calls, direct block exit and deliberately unawaited calls.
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


/-- Checking an unawaited call runs in the same initial turn as the
    first push. The test can finish while the callee still has a
    pending promise. Drain that last reaction as well. -/
def immediate (p : Program) (a : Scope) (s : State) : Option State := do
  guard (p.form = .function false)
  let t ← compare p a.env s
  let u ← settle t 0
  let v ← subscribe u 0 .observe
  let w ← returned v (.dispose 1)
  let x ← beginAwait a.env 1 a.x w
  let y ← ResourceQueue.step x
  guard (y.finished = some success)
  let some (.pending []) := y.jobs.lookup 1 | none
  let z ← returned y (.dispose 1)
  settle z 1

structure Overlap (p : Program) (a : Scope) (s result : State) : Prop where
  steps : ∃ t u v w x y z, compare p a.env s = some t ∧ settle t 0 = some u ∧
    subscribe u 0 .observe = some v ∧ fire v (.dispose 1) = some (success,w) ∧
    beginAwait a.env 1 a.x w = some x ∧ ResourceQueue.Executes x y ∧
    y.finished = some success ∧ y.jobs.lookup 1 = some (.pending []) ∧
    fire y (.dispose 1) = some (success,z) ∧ settle z 1 = some result

theorem overlap {p a s result} (ok : immediate p a s = some result) : Overlap p a s result := by
  obtain ⟨_,_,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,seen,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨u,done,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨v,finish,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨w,one,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨x,two,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨y,signal,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,ended,tail⟩ := Assign.bind_some_iff.mp tail
  cases phase : y.jobs.lookup 1 with
  | none => rw [phase] at tail; cases tail
  | some answer =>
    rw [phase] at tail
    cases answer with
    | settled => cases tail
    | pending ks =>
      cases ks with
      | cons => cases tail
      | nil =>
        obtain ⟨z,last,post⟩ := Assign.bind_some_iff.mp tail
        exact ⟨t,u,v,w,x,y,z,seen,done,finish,ErmState.fulfilled one,two,
          ResourceQueue.step_iff.mp signal,gate.mp ended,phase,ErmState.fulfilled last,post⟩

def listen (form : Form) (s : State) : Option State := do
  let t ← match form with
    | .function true => subscribe s 1 (.complete 0)
    | .block .. => some s
    | _ => none
  subscribe t 0 .observe

def caller (form : Form) (s : State) : Option State := do
  match form with
  | .function true => returned (← settle s 1) (.complete 0)
  | .block .. => pure s
  | _ => none

def waited (p : Program) (a : Scope) (s : State) : Option State := do
  let t ← listen p.form s
  let u ← remaining p.form a t
  let v ← caller p.form u
  let w ← compare p a.env v
  ErmAbrupt.done w

theorem ordered {p : Program} {a s out} (begin : first p.form a = some s)
    (ok : waited p a s = some out) :
    ∃ t u v w, listen p.form s = some t ∧ Called p.form a s t u ∧ caller p.form u = some v ∧
      compare p a.env v = some w ∧ ErmAbrupt.done w = some out := by
  obtain ⟨t,sub,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,exec,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨v,body,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨w,cmp,last⟩ := Assign.bind_some_iff.mp tail
  exact ⟨t,u,v,w,sub,called begin exec,body,cmp,last⟩

end JsProof.Test262.ErmFlow
