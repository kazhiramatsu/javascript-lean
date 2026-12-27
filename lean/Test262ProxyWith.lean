import Test262ProxyWithRun

/-!
Only a non-strict Script can contain the with productions. The nested
closure directive is checked by the reader independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def start (helper : Helpers) : World := {helper}

def Program.run (p : Program) (helper : Helpers) : Option World :=
  execute (start helper) p.commands

def Program.check (p : Program) (helper : Helpers) : Bool :=
  p.commands.any Command.scope && (p.run helper).any fun s => s.events.any Event.observation

def Program.Success (p : Program) (helper : Helpers) : Prop :=
  p.commands.any Command.scope = true ∧
    ∃ s, Ran (start helper) p.commands s ∧ s.events.any Event.observation = true

theorem check_iff {p : Program} {helper} :
    p.check helper = true ↔ p.Success helper := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · intro done
    cases hit : p.run helper with
    | none => rw [hit] at done; cases done.2
    | some t =>
      rw [hit] at done
      exact ⟨done.1,t,execute_iff.mp hit,done.2⟩
  · rintro ⟨seen,t,ran,events⟩
    exact ⟨seen,by rw [Program.run,execute_iff.mpr ran]; exact events⟩

def Pass (helper : Helpers) (strict : Bool) (effective : String) : Prop :=
  strict = false ∧
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success helper

theorem pass {helper} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check helper = true) :
    Pass helper false (script false src) :=
  ⟨rfl,ts,p,lexedWith lexAll bind comment lex false,read,check_iff.mp checked⟩

theorem no_strict {helper effective} : ¬ Pass helper true effective := by
  intro hit
  cases hit.1
end JsProof.Test262.ProxyWith
