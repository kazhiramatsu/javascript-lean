import FlowAnnexParameterRun
import Test262AnnexParameter

/-!
A complete source determines both observations and the visibility
of f after the wrapper returns. Protected formal and lexical bindings
keep their incoming value even when the block is executed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexParameterComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexParameter (Origin)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {o : Origin} {s t u z : State} {v : V} {strict : Bool} {name : String} {lit : Literal}


open AnnexParameter (lex parse check Slot)
variable {p : AnnexParameter.Program}

def Observed (p : AnnexParameter.Program) := ∃ z, Trace (execute p) {} () z

theorem observed_iff : Observed p ↔ ∃ z, AnnexParameter.Runs p z :=
  exists_congr fun _ => execute_iff

theorem check_iff : check p = true ↔ Observed p :=
  AnnexParameter.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {src : String} : Pass strict src ↔ AnnexParameter.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexParameter.replay (pass_iff.mp ok)

theorem no_strict (src : String) : ¬ Pass true src := fun h => nomatch h.1

theorem observes {src : String} (ok : Pass strict src) :
    ∃ ts p z, LexedWith lex strict src ts ∧ parse ts = some p ∧ Trace (execute p) {} () z ∧
    p.origin.first = p.first.value ∧ p.origin.second = p.second.value ∧
    z.checked = p.count ∧ z.globals.own (key "f") = none ∧
    (p.origin.home = .caller →
      Slot z "init" p.origin.first ∧ Slot z p.origin.slot p.origin.second ∧ z.locals = {}) := by
  obtain ⟨_,ts,p,toks,parsed,z,run⟩ := ok
  exact ⟨_,_,_,toks,parsed,run,(execute_iff.mp run).correct⟩

theorem preserves {src : String} (ok : Pass strict src) :
    ∃ ts p z, LexedWith lex strict src ts ∧ parse ts = some p ∧ Trace (execute p) {} () z ∧
    ((¬ AnnexBarrier.Eligible p.origin.path .f) → p.first.value = p.second.value) ∧
    (∀ n, p.origin = .writable n → p.first.value = .undef ∧ p.second.value = num n) := by
  obtain ⟨_,ts,p,toks,parsed,z,run⟩ := ok
  obtain ⟨first,second,_⟩ := (execute_iff.mp run).correct
  refine ⟨_,_,_,toks,parsed,run,?_,?_⟩
  · exact fun no => first.symm.trans ((AnnexParameter.second_eq no).symm.trans second)
  · intro n eq
    rw [eq] at first second
    exact ⟨first.symm,second.symm⟩

end JsProof.Test262.AnnexParameterComposition
