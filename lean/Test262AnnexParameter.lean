import Test262AnnexParameterRead

/-!
Every accepted source maps to one execution with the two predicted observations, an absent global f property and a released wrapper frame. In particular no selected block can overwrite a protected formal or lexical name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexParameter
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)

def check (p : Program) := (run p).isSome

theorem check_iff : check p = true ↔ ∃ t, Runs p t := by
  constructor
  · intro yes
    unfold check at yes
    cases runEq : run p with
    | some t => exact ⟨t,run_iff.mp runEq⟩
    | none => rw [runEq] at yes;cases yes
  · rintro ⟨t,done⟩
    rw [check,run_iff.mpr done];rfl

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ ∃ t, Runs p t

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨mode,ts,p,toks,parsed,result⟩ := ok
  exact ⟨mode,ts,p,toks,parsed,check_iff.mpr result⟩

theorem no_strict (src) : ¬Pass true src := fun h => nomatch h.1

theorem Pass.observes (ok : Pass strict src) :
    ∃ ts p z, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs p z ∧
    p.origin.first = p.first.value ∧ p.origin.second = p.second.value ∧
    z.checked = p.count ∧ z.globals.own (key "f") = none ∧
    (p.origin.home = .caller →
      Slot z "init" p.origin.first ∧ Slot z p.origin.slot p.origin.second ∧ z.locals = {}) := by
  obtain ⟨_,ts,p,toks,parsed,z,run⟩ := ok
  exact ⟨ts,p,z,toks,parsed,run,run.correct⟩

theorem Pass.protected (ok : Pass strict src) :
    ∃ ts p z, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs p z ∧
    ((¬Eligible p.origin.path .f) → p.first.value = p.second.value) ∧
    (∀ n, p.origin = .writable n → p.first.value = .undef ∧ p.second.value = num n) := by
  obtain ⟨_,ts,p,toks,parsed,z,run⟩ := ok
  obtain ⟨first,second,_⟩ := run.correct
  refine ⟨ts,p,z,toks,parsed,run,?_,?_⟩
  · exact fun no => first.symm.trans ((second_eq no).symm.trans second)
  · intro n eq
    rw [eq] at first second
    exact ⟨first.symm,second.symm⟩

end JsProof.Test262.AnnexParameter
