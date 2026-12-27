import Test262FunctionMetadataParse
import Test262FunctionMetadataRun

/-!
All helper effects and comparison observations must occur, in source
order, in the fresh Script realm. Parser and operation failures never
count as a checked observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

def Program.run (p : Program) : Option State := series {} p.commands

def Program.check (p : Program) : Bool :=
  p.observes && p.run.isSome

def Program.Success (p : Program) : Prop :=
  p.observes = true ∧ ∃ final, Runs {} p.commands final ∧ final.events.length = count p.commands

theorem Program.success {p : Program} (ok : p.check = true) : p.Success := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_⟩
  cases done : p.run with
  | none => rw [done] at ok; cases ok.2
  | some final =>
    unfold run at done
    have complete := runs done
    refine ⟨final,complete,?_⟩
    rw [complete.observations]
    exact Nat.zero_add _

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.success ok⟩
end JsProof.Test262.FunctionMetadata
