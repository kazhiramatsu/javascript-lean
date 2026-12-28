import Test262EvalResultParse

/-!
A positive complete Script certificate includes all receiver-independent calls, exact observation multiplicity and their state transitions. Closed compilation permissions imply the identity result for every eval call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalResult
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)

def both (p : Program) := check false p && check true p

theorem both_iff (p : Program) :
    both p = true ↔ ∀ strict, ∃ os t, Observed strict p os t := by
  rw [both,Bool.and_eq_true]
  constructor
  · intro ok strict
    cases strict
    · exact check_iff.mp ok.1
    · exact check_iff.mp ok.2
  · intro ok
    exact ⟨check_iff.mpr (ok false),check_iff.mpr (ok true)⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p os t, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed strict p os t

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : both p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨os,t,observed⟩ := (both_iff p).mp ok strict
  exact ⟨ts,p,os,t,lexedWith lex bind comment tokens strict,parsed,observed⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check strict p = true := by
  obtain ⟨ts,p,os,t,tokens,parsed,observed⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr ⟨os,t,observed⟩⟩

theorem Pass.effects {strict src} (ok : Pass strict src) :
    ∃ (ts : Tokens) (p : Program) (os : List Observation) (t : State), LexedWith lex strict src ts ∧ Read.commands (ts.length+1) ts = some p.commands ∧
      p.run strict = some (os,t) ∧ os.length = count p.commands ∧ 0 < os.length ∧
      ∀ o ∈ os, ∃ command before after, Command.test command ∈ p.commands ∧
        Probed p.canCompile strict command before o after := by
  obtain ⟨ts,p,os,t,tokens,parsed,observed⟩ := ok
  obtain ⟨start,_,execution⟩ := observed.setup
  exact ⟨ts,p,os,t,tokens,parse_iff.mp parsed,run_iff.mpr observed.setup,
    observed.countExact,observed.positive,fun _ mem => execution.effect mem⟩

theorem closed_gate {p : Program} {caller os t} (ok : Observed caller p os t)
    (gate : p.canCompile = false) {o} (seen : o ∈ os) :
    o.actual = o.argument := by
  obtain ⟨s,_,seq⟩ := ok.setup
  obtain ⟨cmd,s,t,_,probe⟩ := seq.effect seen
  cases input : asText o.argument with
  | none => exact (probe.identity input).1
  | some text =>
    have opens := (probe.nested input).1
    rw [gate] at opens
    cases opens

end JsProof.Test262.EvalResult
