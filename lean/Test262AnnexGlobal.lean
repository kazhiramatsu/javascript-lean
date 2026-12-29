import Test262AnnexGlobalRead

/-!
The third host Script supplies true after all descriptor and value checks. For a fresh direct Script the final publication admits distinct completion projections and is routed through the diagnostic gate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexGlobal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Literal Block Form Reader enter get invoke)
open AnnexProperty (Initial self view expectation afterProbe allowed permit)
open AnnexOverwrite (Flags realm globalId)

def checkKind (completion : Bool) (p : Program) :=
  decide (p.initial.prior = !completion) && (run p).isSome

def Accepted (completion : Bool) (p : Program) :=
  p.initial.prior = !completion ∧ ∃ t, Runs p t

theorem check_iff : checkKind flag p = true ↔ Accepted flag p := by
  rw [checkKind,Bool.and_eq_true,decide_eq_true_eq,Accepted]
  apply and_congr_right
  intro _
  constructor
  · intro yes
    cases eq : run p with
    | some t => exact ⟨t,run_iff.mp eq⟩
    | none => rw [eq] at yes;cases yes
  · rintro ⟨_,ok⟩
    rw [run_iff.mpr ok];rfl

def Pass (completion strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Accepted completion p

theorem pass_sloppy {raw header body : String} {ts p flag}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkKind flag p = true) : Pass flag false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass flag strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ checkKind flag p = true := by
  obtain ⟨mode,ts,p,toks,parse,result⟩ := ok
  exact ⟨mode,ts,p,toks,parse,check_iff.mpr result⟩

theorem no_strict (src flag) : ¬Pass flag true src := fun h => nomatch h.1

theorem Pass.host (ok : Pass false strict src) :
    ∃ ts rest p s t u v z, LexedWith lex strict src ts ∧ aliasVar ts = some rest ∧
      parse ts = some p ∧ HostScripts rest p ∧ Steps p s t u v z ∧ Effects p s t u v z ∧
      ∀ payload, reported p.initial p.block.form payload = truth := by
  obtain ⟨_,ts,p,toks,matchP,flag,_,_,_,_,_,done⟩ := ok
  obtain ⟨rest,begin,straight | host⟩ := parsed matchP
  · rw [straight.1] at flag; cases flag
  · exact ⟨_,_,_,_,_,_,_,_,toks,begin,matchP,host,done,done.effects,insensitive flag _⟩

theorem Pass.completion (ok : Pass true strict src) :
    ∃ ts rest p s t u v z, LexedWith lex strict src ts ∧ aliasVar ts = some rest ∧
      parse ts = some p ∧ Straight rest p ∧ Steps p s t u v z ∧ Effects p s t u v z ∧
      get z .global .f = some fn ∧ reported p.initial p.block.form (some fn) = fn ∧
      reported p.initial p.block.form (some fn) ≠ reported p.initial p.block.form none := by
  obtain ⟨_,ts,p,toks,matchP,flag,_,_,_,_,_,done⟩ := ok
  obtain ⟨rest,begin,straight | host⟩ := parsed matchP
  · exact ⟨_,_,_,_,_,_,_,_,toks,begin,matchP,straight,done,done.effects,
      done.effects.fresh straight.1⟩
  · obtain ⟨_,_,eq,existing,_⟩ := host
    rw [eq,existing] at flag
    cases flag

end JsProof.Test262.AnnexGlobal
