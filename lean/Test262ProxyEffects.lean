import Test262ProxyEffectsRead
import Test262ProxyEffectsRun

/-!
Check every requested Script variant separately. A strict Script and a sloppy
Script can observe different results for the same false-valued deletion trap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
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





def Program.run (p : Program) (strict : Bool) : Option Action := do
  execute (← p.plan.start strict) p.commands

def Program.verified (p : Program) (strict : Bool) : Bool :=
  p.commands.any Command.observes && (p.run strict).isSome

def Program.Success (p : Program) (strict : Bool) : Prop :=
  p.commands.any Command.observes = true ∧
  ∃ s es t, p.plan.start strict = some s ∧ Ran s p.commands (es,t) ∧
    es.length = (p.commands.filter Command.observes).length

theorem verified_iff {p : Program} {strict} : p.verified strict = true ↔ p.Success strict := by
  rw [Program.verified,Bool.and_eq_true]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok.2
    | some out =>
      obtain ⟨es,t⟩ := out
      rw [Program.run] at hit
      obtain ⟨s,initial,ran⟩ := unpack hit
      have run := execute_iff.mp ran
      exact ⟨ok.1,s,es,t,initial,run,run.count⟩
  · rintro ⟨seen,s,es,t,initial,ran,_⟩
    have hit : p.run strict = some (es,t) := repack initial (execute_iff.mpr ran)
    exact ⟨seen,by rw [hit]; rfl⟩

def check (required : Modes) (p : Program) : Bool :=
  (!required.includes false || p.verified false) && (!required.includes true || p.verified true)

theorem check_iff {required p} :
    check required p = true ↔ ∀ strict, required.includes strict = true → p.Success strict := by
  rw [check,Bool.and_eq_true]
  constructor
  · intro ok strict h
    apply verified_iff.mp
    cases strict with
    | false =>
      have yes := ok.1
      rw [h] at yes
      exact yes
    | true =>
      have yes := ok.2
      rw [h] at yes
      exact yes
  · intro ok
    have valid (strict : Bool) : (!required.includes strict || p.verified strict) = true := by
      cases h : required.includes strict with
      | false => rfl
      | true => exact verified_iff.mpr (ok strict h)
    exact ⟨valid false,valid true⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success strict

theorem pass {required} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check required p = true) (strict : Bool) (on : required.includes strict = true) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp ok strict on⟩
end JsProof.Test262.ProxyEffects
