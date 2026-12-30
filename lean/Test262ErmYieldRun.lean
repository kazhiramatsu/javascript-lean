import Test262ErmYieldBody

/-!
Exact ordering for the no-overlap pair of next calls. Promise ids are distinct from heap references.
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

def order : List Task :=
  [.relay 2,.collect 1 0,.dispose 4,.collect 1 1,.complete 0,.observe]

def run (p : Program) : Option State := do
  let a ← start p
  let (j,t) ← second p a
  let s ← observe p a.env j t
  guard (s.executed = order)
  guard (ErmFlow.dense a.env [p.resource.pushed,p.caller] s = some ())
  pure s

def Execution (p : Program) (s : State) : Prop :=
  ∃ a j t, Paused p a ∧ Resumed p a j t ∧ Observed p a.env j t s ∧
    s.executed = order ∧ ErmFlow.dense a.env [p.resource.pushed,p.caller] s = some ()

theorem executed {p s} (ok : run p = some s) : Execution p s := by
  obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,t⟩,last,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,checks,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,sequence,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,full,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨a,j,t,retained first,resumed last,observed checks,gate.mp sequence,gate.mp full⟩

def Runs (p : Program) := ∃ s, run p = some s ∧ Execution p s
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s => exact ⟨s,answer,executed answer⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmYield
