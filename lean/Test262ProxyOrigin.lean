import Test262ProxyOriginRead
import Test262ProxyOriginRun

/-!
Complete script and host cardinality, including the effective strictness.
Each assertion has a corresponding observed caller-realm event.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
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




def Program.run (p : Program) : Option Action := do
  execute (← p.plan.start) p.commands

def Program.scope (p : Program) (hosts : Nat) : Bool :=
  p.plan.origin.hosts == hosts && p.commands.any Command.observes

def Program.check (p : Program) (hosts : Nat) : Bool := p.scope hosts && p.run.isSome

def Program.Success (p : Program) (hosts : Nat) : Prop :=
  p.plan.origin.hosts = hosts ∧ p.commands.any Command.observes = true ∧
  ∃ s es t, p.plan.start = some s ∧ Ran s p.commands (es,t) ∧
    es.length = (p.commands.filter Command.observes).length

theorem check_iff {p : Program} {hosts} : p.check hosts = true ↔ p.Success hosts := by
  rw [Program.check,Program.scope,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok.2
    | some out =>
      obtain ⟨es,t⟩ := out
      rw [Program.run] at hit
      obtain ⟨s,initial,ran⟩ := unpack hit
      have run := execute_iff.mp ran
      exact ⟨Nat.eq_of_beq_eq_true ok.1.1,ok.1.2,s,es,t,initial,run,run.count⟩
  · rintro ⟨count,seen,s,es,t,initial,ran,_⟩
    have hit : p.run = some (es,t) := repack initial (execute_iff.mpr ran)
    exact ⟨⟨by rw [count]; exact Nat.beq_refl _,seen⟩,by rw [hit]; rfl⟩

def Pass (hosts : Nat) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success hosts

theorem pass {hosts} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check hosts = true) (strict : Bool) :
    Pass hosts strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp ok⟩
end JsProof.Test262.ProxyOrigin
