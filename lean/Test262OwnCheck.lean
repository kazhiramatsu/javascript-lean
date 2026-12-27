import Test262OwnCheckRead
import Test262OwnCheckStep

/-!
Own-property probes from complete synchronous Scripts in fresh strict and non-strict
realms. A certificate entails every assertion in order and normal completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.OwnCheck
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def execute : State → List Command → Option State
  | s,[] => some s
  | s,c::cs => do execute (← step s c) cs

inductive Ran : State → List Command → State → Prop where
  | done : Ran s [] s
  | next : Step s c t → Ran t cs u → Ran s (c::cs) u

theorem execute_iff {s cs t} : execute s cs = some t ↔ Ran s cs t := by
  constructor
  · intro ok
    induction cs generalizing s with
    | nil => cases ok; exact .done
    | cons c cs ih =>
      obtain ⟨u,first,rest⟩ := unpack ok
      exact .next (step_iff.mp first) (ih rest)
  · intro h
    induction h with
    | done => rfl
    | next p _ ih => rw [execute,step_iff.mpr p]; exact ih

theorem Ran.unique {s cs t u} (p : Ran s cs t) (q : Ran s cs u) : t = u :=
  Option.some.inj ((execute_iff.mpr p).symm.trans (execute_iff.mpr q))

def Program.run (p : Program) := execute initial p.commands

def Program.check (p : Program) : Bool := p.commands.any Command.observes && p.run.isSome

def Program.Success (p : Program) : Prop :=
  p.commands.any Command.observes = true ∧ ∃ t, Ran initial p.commands t

theorem check_iff {p : Program} : p.check = true ↔ p.Success := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · intro ok
    cases run : p.run with
    | none => rw [run] at ok; cases ok.2
    | some t => exact ⟨ok.1,t,execute_iff.mp run⟩
  · rintro ⟨seen,t,h⟩
    exact ⟨seen,by rw [Program.run,execute_iff.mpr h];rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩
end JsProof.Test262.OwnCheck
