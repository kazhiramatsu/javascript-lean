import Test262ActivationScopeRead

/-!
A checked Script determines the parsed activation site and its observable postconditions. The strict lexical branch proves both constructor reads. The parameter branch also reconstructs and parses the complete inner string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ActivationScope
open GeneratorMeta (V key ascii num str flag unpack repack)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexEval (Reader)
open ObjectBox (World put)
open CompoundEnv (referenceError referenceMatch)

def succeeds (strict : Bool) (p : Program) := (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def Effects (p : Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ last, Runs mode p last := by
  constructor
  · intro ok
    cases result : run mode p with
    | none => rw [succeeds,result] at ok; cases ok
    | some last => exact ⟨last,run_iff.mp result⟩
  · rintro ⟨last,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds false p = true) : Pass false (script false raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens false,parsed,run⟩

theorem pass_strict {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds true p = true) : Pass true (script true raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens true,parsed,run⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩


theorem Pass.observes (ok : Pass strict src) :
    ∃ ts p out, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      Runs strict p out ∧
      (∀ b, p = .block b → strict = true ∧ out = .caught trace ∧
        observed last "err1" = true ∧ observed last "err2" = true) ∧
      (∀ r, p = .parameter r → ∃ s t, out = .parameter s t ∧
        AnnexConflict.Decoded inner [r.argument] s ∧ t.events = r.position.order ∧
        t.frame.get "x" = some (text r.expected) ∧
        FunctionReturn.fetch "x" t.frame.captured = some (text r.outer)) := by
  obtain ⟨ts,p,out,tokens,parsed,ran⟩ := ok
  refine ⟨ts,p,out,tokens,consumed parsed,ran,?_,?_⟩
  · intro b eq
    cases eq
    obtain ⟨mode,_,result,_,_,_,_,first,second⟩ := ran.block_effect
    exact ⟨mode,result,first,second⟩
  · intro r eq
    cases eq
    obtain ⟨s,t,result,decoded,_,order,seen,_,outer⟩ := ran.parameter_effect
    exact ⟨_,_,result,decoded,order,seen,outer⟩

end JsProof.Test262.ActivationScope
