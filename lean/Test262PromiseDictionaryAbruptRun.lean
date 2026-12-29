import Test262PromiseDictionaryJobs
import Test262PromiseDictionaryAbruptExecute

/-!
Phase proofs retain the trace, constructor side effects, original error identity, native resolver segment and the bounded reaction sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryAbrupt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Observed observed observed_sound)

def check (p : Program) (x : Returned) : Bool :=
  decide (x.events = trace p.site p.op) &&
  decide (x.state.actions = actions x.id p.site) &&
  rejected x &&
  observed x.state.world x.id p.expected 2

def verify (p : Program) : Bool := (start p).any (check p)

structure Accepted (p : Program) (x : Returned) : Prop where
  steps : Steps p x
  order : x.events = trace p.site p.op
  actions : x.state.actions = PromiseDictionaryAbrupt.actions x.id p.site
  rejected : x.state.world.tasks.lookup x.id = some (.settled (.rejected original))
  async : Observed x.state.world x.id p.expected 2

def Passed (p : Program) : Prop := ∃ x, Accepted p x

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases startOk : start p with
  | none => rw [startOk] at ok; cases ok
  | some x =>
    rw [startOk,Option.any_some,check,Bool.and_eq_true,
      Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨log,acts⟩,reason⟩,jobs⟩ := ok
    exact ⟨x,steps startOk,of_decide_eq_true log,of_decide_eq_true acts,
      rejected_iff.mp reason,observed_sound jobs⟩
end JsProof.Test262.PromiseDictionaryAbrupt
