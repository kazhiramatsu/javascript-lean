import Test262ClassBindingsParse
import Test262ClassBindingsInitialize
import Test262ClassBindingsAssertions

/-!
The accepted Script, including its prefix and post-class observations,
has a staged class initialization and assertion derivation. Early reads
must hit the class's own uninitialized binding, not an absent outer name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

structure Report where
  ready : State
  finished : Boundary
  exposed : State
  result : ResultState

def Definition.run (d : Definition) : Option Report := do
  let ready ← d.prepare
  let endState ← elements d ready d.members
  let exposed ← d.complete endState
  let result ← posts exposed d.after
  return ⟨ready,endState,exposed,result⟩

structure Executed (d : Definition) (r : Report) : Prop where
  initialized : Prepared d r.ready
  evaluated : Sequence d r.ready d.members r.finished
  completed : Completed d r.finished r.exposed
  observed : AllObserved r.exposed d.after r.result

theorem executed {d : Definition} {r} (ok : d.run = some r) : Executed d r := by
  rw [Definition.run] at ok
  obtain ⟨s,prep,ok⟩ := Defaults.splitBind ok
  obtain ⟨stop,run,ok⟩ := Defaults.splitBind ok
  obtain ⟨t,done,ok⟩ := Defaults.splitBind ok
  obtain ⟨out,hit,ok⟩ := Defaults.splitBind ok
  cases ok
  exact ⟨prepared prep,sequence run,completed done,all_observed hit⟩

def Program.execute : Program → Option (List Observation)
  | .definition d => do return (← d.run).result.events
  | .early p => do
    let .referenceError ← p.result | none
    return [.referenceError]

inductive Evaluated : Program → List Observation → Prop where
  | definition {d r} : Executed d r → NameRead d.form →
      Evaluated (.definition d) r.result.events
  | early {p : EarlyRead} : p.result = some .referenceError → p.parent = p.name →
      Evaluated (.early p) [.referenceError]

theorem evaluated {p : Program} {out} (ok : p.execute = some out) : Evaluated p out := by
  cases p with
  | definition d =>
    rw [Program.execute] at ok
    obtain ⟨report,did,ok⟩ := Defaults.splitBind ok
    cases ok
    exact .definition (executed did) (name_read d.form)
  | early probe =>
    rw [Program.execute] at ok
    obtain ⟨answer,hit,ok⟩ := Defaults.splitBind ok
    cases answer <;> cases ok
    exact .early hit (early_iff.mp hit)

def Program.check (p : Program) : Bool := p.valid && p.execute.isSome

def Program.Success (p : Program) : Prop := p.valid = true ∧ ∃ out, Evaluated p out

theorem success {p : Program} (ok : p.check = true) : p.Success := by
  rw [Program.check,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_⟩
  cases done : p.execute with
  | none => rw [done] at ok; cases ok.2
  | some out => exact ⟨out,evaluated done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,success ok⟩
end JsProof.Test262.ClassBindings
