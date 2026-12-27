import Test262ClassPrivateEvalParse
import Test262ClassPrivateEvalField
import Test262ClassPrivateEvalThrow

/-!
Complete outer Script and decoded inner eval Script, with one
ordered assertion trace. Class code is strict. The accepted nonclass
probes fail before any potentially strictness-sensitive receiver access.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

def Program.run : Program → Option (List Event)
  | .early e => e.run
  | .field f => f.run
  | .method m => m.run

def Program.check (p : Program) : Bool := p.run.isSome

def Program.Passed (p : Program) (events : List Event) : Prop :=
  match p with
  | .early e => e.Passed events
  | .field f => f.Passed events
  | .method m => m.Passed events

theorem Program.sound {p : Program} (ok : p.check = true) : ∃ events, p.Passed events := by
  rw [check] at ok
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok
  | some events =>
    refine ⟨events,?_⟩
    cases p with
    | early e => exact Early.passed ran
    | field f => exact Initializer.passed ran
    | method m => exact Method.passed ran

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p events, LexedWith lexAll strict effective ts ∧ Read.raw ts = some p ∧
    Read.inner p.marker p.params p.code.text = some p.code ∧ p.Passed events

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨events,run⟩ := Program.sound ok
  exact ⟨ts,p,events,lexedWith lexAll bind comment tokens strict,
    (parsed read).1,(parsed read).2,run⟩
end JsProof.Test262.Classes.PrivateEval
