import Test262ProxyCallRead
import Test262ProxyCallRun

/-!
Bind the exact source and helper environment to an execution with at
least one callback and one checked observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def audited (es : List Event) : Bool :=
  es.any Event.observation && es.any fun e => !e.observation

def Program.run (p : Program) (helper : Bool) : Option Action := do
  let initial ← p.setup.start helper
  execute initial p.commands

def Program.check (p : Program) (helper : Bool) : Bool :=
  (p.run helper).any fun out => audited out.1

def Program.Success (p : Program) (helper : Bool) : Prop :=
  ∃ initial es last, p.setup.start helper = some initial ∧
    Ran initial p.commands (es,last) ∧ audited es = true

theorem check_iff {p : Program} {helper} :
    p.check helper = true ↔ p.Success helper := by
  constructor
  · intro ok
    cases hit : p.run helper with
    | none => rw [Program.check,hit] at ok; cases ok
    | some out =>
      obtain ⟨es,t⟩ := out
      rw [Program.check,hit] at ok
      rw [Program.run] at hit
      obtain ⟨initial,start,ran⟩ := unpack hit
      exact ⟨initial,es,t,start,execute_iff.mp ran,ok⟩
  · rintro ⟨initial,es,t,start,ran,seen⟩
    have valid : p.run helper = some (es,t) := repack start (execute_iff.mpr ran)
    rw [Program.check,valid]; exact seen

def Pass (helper : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success helper

theorem pass {helper} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check helper = true) (strict : Bool) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp ok⟩
end JsProof.Test262.ProxyCall
