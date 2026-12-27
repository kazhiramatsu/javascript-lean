import Test262WithScopeRead
import Test262WithScopeRun

/-!
The original Script must enter a with environment and finish with an
observation. An execution bound may withhold a certificate. It cannot
produce success without a complete derivation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Event.entered : Event → Bool
  | .enter _ => true
  | _ => false

def Event.observed : Event → Bool
  | .check .. | .missing _ => true
  | _ => false

def Program.run (p : Program) (budget : Nat) : Option World := do
  execute budget (← p.initial)

def Program.checkAt (p : Program) (budget : Nat) : Bool :=
  p.code.endsCheck && (p.run budget).any fun s =>
    s.trace.any Event.entered && s.trace.any Event.observed

def Program.check (p : Program) := p.checkAt 1536

def Program.Success (p : Program) : Prop :=
  p.code.endsCheck = true ∧ ∃ m s, p.initial = some m ∧ Ran m s ∧
    s.trace.any Event.entered = true ∧ s.trace.any Event.observed = true

theorem checked {p : Program} {n} (h : p.checkAt n = true) : p.Success := by
  obtain ⟨tail,run⟩ := Bool.and_eq_true _ _ |>.mp h
  cases res : p.run n with
  | none => rw [res] at run; cases run
  | some s =>
    rw [res] at run
    obtain ⟨m,start,hit⟩ := unpack res
    exact ⟨tail,m,s,start,execute_sound hit,(Bool.and_eq_true _ _).mp run⟩

theorem check_iff {p : Program} : p.Success ↔ ∃ n, p.checkAt n = true := by
  constructor
  · rintro ⟨ends,m,s,start,ran,entered,observed⟩
    obtain ⟨n,hit⟩ := ran_iff.mp ran
    have run : p.run n = some s := repack start hit
    refine ⟨n,?_⟩
    rw [Program.checkAt,ends,run]
    exact (Bool.and_eq_true _ _).mpr ⟨rfl,(Bool.and_eq_true _ _).mpr ⟨entered,observed⟩⟩
  · rintro ⟨_,hit⟩
    exact checked hit

def Pass (strict : Bool) (effective : String) : Prop :=
  strict = false ∧
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (evaluated : p.check = true) :
    Pass false (script false src) :=
  ⟨rfl,ts,p,lexedWith lexAll bind comment lex false,read,checked evaluated⟩

theorem no_strict {effective} : ¬ Pass true effective := by
  intro h
  cases h.1
end JsProof.Test262.WithScope
