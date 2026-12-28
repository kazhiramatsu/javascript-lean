import Test262IteratorResumeRun

/-!
Source-bound proof for re-entry at suspended-start, during normal
execution, and at suspended-yield. No result is produced if the selected
profile lacks the necessary hook, continuation or assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def execute (s : State) : List Observation → Option State
  | [] => some s
  | q::rest => do execute (← run s q) rest

inductive Steps : State → List Observation → State → Prop
  | done : Steps s [] s
  | more : Step s t q → Steps t rest z → Steps s (q::rest) z

theorem steps_iff {s qs z} : execute s qs = some z ↔ Steps s qs z := by
  constructor
  · intro ok
    induction qs generalizing s with
    | nil => cases ok;exact .done
    | cons q rest ih =>
      obtain ⟨_,first,tail⟩ := unpack ok
      exact .more (step_iff.mp first) (ih tail)
  · intro valid
    induction valid with
    | done => rfl
    | more first _ tail => exact repack (step_iff.mpr first) tail

theorem Steps.unique {s qs z other} (a : Steps s qs z) (b : Steps s qs other) :
    z = other := Option.some.inj ((steps_iff.mpr a).symm.trans (steps_iff.mpr b))

def Program.run (p : Program) : Option State := do
  let s ← prepare p.setup
  execute s p.operations

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) :=
  ∃ s z, Prepared p.setup s ∧ Steps s p.operations z

theorem check {p : Program} (ok : p.both = true) : Passed p := by
  cases hit : p.run with
  | none => rw [Program.both,hit] at ok;cases ok
  | some z =>
    obtain ⟨_,entry,ran⟩ := unpack hit
    exact ⟨_,_,prepare_sound entry,steps_iff.mp ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check checked⟩
end JsProof.Test262.IteratorResume
