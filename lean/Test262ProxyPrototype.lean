import Test262ProxyPrototypeRead
import Test262ProxyPrototypeRun

/-!
A complete synchronous Script profile for proxy prototype and extensibility
operations. Both Script variants have the same behavior in this grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Program.run (p : Program) : Option Trace := execute {} p.commands

def Program.check (p : Program) : Bool :=
  p.commands.any Command.observes && p.run.any fun pair => !pair.2.links.isEmpty

def Program.Success (p : Program) : Prop :=
  p.commands.any Command.observes = true ∧ ∃ events t, Ran {} p.commands (events,t) ∧ (!t.links.isEmpty) = true

theorem check_iff {p : Program} : p.check = true ↔ p.Success := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · intro done
    cases hit : p.run with
    | none => rw [hit] at done; cases done.2
    | some out =>
      obtain ⟨es,t⟩ := out
      rw [hit] at done
      exact ⟨done.1,es,t,execute_iff.mp hit,done.2⟩
  · rintro ⟨seen,es,t,ran,links⟩
    exact ⟨seen,by rw [Program.run,execute_iff.mpr ran]; exact links⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩
end JsProof.Test262.ProxyPrototype
