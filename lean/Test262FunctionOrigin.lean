import Test262FunctionOriginRead
import Test262FunctionOriginRun

/-!
The complete effective source and required number of foreign realms are
part of the theorem. Every assertion gives exactly one trace entry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem Step.count {s c es t} (ok : Step s c (es,t)) :
    es.length = if c.observes then 1 else 0 := by
  cases ok <;> rfl

theorem Ran.count {s cs es t} (ok : Ran s cs (es,t)) :
    es.length = (cs.filter Command.observes).length := by
  suffices ∀ {out}, Ran s cs out → out.1.length = (cs.filter Command.observes).length from
    this ok
  clear ok
  intro out run
  induction run with
  | done => rfl
  | @more _ c es _ cs tail _ head _ ih =>
    change (es ++ tail).length = _
    change tail.length = _ at ih
    rw [List.length_append,head.count,ih,List.filter_cons]
    cases c.observes with
    | false => exact Nat.zero_add _
    | true => exact Nat.add_comm 1 _



def Program.run (p : Program) : Option Action := execute {} p.commands

def Program.scope (p : Program) (hosts : Nat) : Bool :=
  (p.commands.filter Command.creates).length == hosts && p.commands.any Command.observes

def Program.check (p : Program) (hosts : Nat) : Bool := p.scope hosts && p.run.isSome

def Program.Success (p : Program) (hosts : Nat) : Prop :=
  (p.commands.filter Command.creates).length = hosts ∧
  p.commands.any Command.observes = true ∧
  ∃ es t, Ran {} p.commands (es,t) ∧ es.length = (p.commands.filter Command.observes).length

theorem check_iff {p : Program} {hosts} : p.check hosts = true ↔ p.Success hosts := by
  rw [Program.check,Program.scope,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok.2
    | some out =>
      obtain ⟨es,t⟩ := out
      have ran := execute_iff.mp hit
      exact ⟨Nat.eq_of_beq_eq_true ok.1.1,ok.1.2,es,t,ran,ran.count⟩
  · rintro ⟨count,seen,es,t,ran,_⟩
    exact ⟨⟨by rw [count]; exact Nat.beq_refl _,seen⟩,by rw [Program.run,execute_iff.mpr ran]; rfl⟩

def Pass (hosts : Nat) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success hosts

theorem pass {hosts} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check hosts = true) (strict : Bool) :
    Pass hosts strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp ok⟩
end JsProof.Test262.FunctionOrigin
