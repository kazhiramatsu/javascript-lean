import Test262AnnexScriptRead
import Test262AnnexScriptIssued

/-!
Complete-source check with a disjoint flag for terminal publication diagnostics (block, if and switch). Every accepted Script has a nonempty successful assertion trace. Both payload policies give the same state and captures. The terminal case additionally identifies the saved callable that a publication-result policy would expose.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexScript
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block Slot Command Code Outcome Probe Source
  enter allocate get invoke Step Trace Instantiated Installed claims)
open ScopeEval (allowed)
open AnnexProperty (permit)

def checkKind (terminalSwitch : Bool) (p : Program) : Bool :=
  selectCase terminalSwitch p &&
  match run p with
  | some (some (.primitive .undef),_) => true
  | _ => false

def Verified (terminalSwitch : Bool) (p : Program) :=
  Selected terminalSwitch p ∧ ∃ t, Runs standard p (some .undef,t)

theorem check_iff : checkKind flag p = true ↔ Verified flag p := by
  rw [checkKind,Bool.and_eq_true,select_iff,Verified]
  apply and_congr_right
  intro _
  constructor
  · intro ok
    split at ok
    next step => exact ⟨_,run_iff.mp step⟩
    next => cases ok
  · rintro ⟨t,done⟩
    rw [run_iff.mpr done];rfl

def Pass (terminalSwitch strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Verified terminalSwitch p

theorem pass_sloppy {raw header body : String} {ts p flag}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkKind flag p = true) : Pass flag false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass flag strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ checkKind flag p = true := by
  obtain ⟨mode,ts,p,toks,parsed,result⟩ := ok
  exact ⟨mode,ts,p,toks,parsed,check_iff.mpr result⟩

theorem no_strict (src flag) : ¬Pass flag true src := fun h => nomatch h.1

theorem Pass.observes (accepted : Pass flag strict src) :
    ∃ ts p s t body z, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Executed standard p s t body (some .undef,z) ∧ z.checked = p.count ∧
      0 < p.count ∧ (final p.body).atCell p.home body.2 ∧
      z.globals = body.2.globals ∧ (p.slot.isSome = true → z.locals = {}) := by
  obtain ⟨_,ts,p,toks,parsed,⟨valid,_⟩,z,s,t,b,done⟩ := accepted
  obtain ⟨n,cell⟩ := done.observed valid
  exact ⟨ts,p,s,t,b,z,toks,parsed,done,n,(valid_iff.mp valid).2.1,cell,
    done.environment.1,done.environment.2.2.2⟩

theorem Pass.unaffected (accepted : Pass false strict src) :
    ∃ ts p z, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Runs standard p (some .undef,z) ∧ Runs published p (some .undef,z) := by
  obtain ⟨_,ts,p,toks,parsed,⟨_,clear,_⟩,z,s,t,b,done⟩ := accepted
  exact ⟨ts,p,z,toks,parsed,⟨s,t,b,done⟩,done.agree clear⟩

theorem Pass.sensitive (accepted : Pass true strict src) :
    ∃ ts p z i r, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Runs standard p (some .undef,z) ∧ Runs published p (some (.object i),z) ∧
      Saved z i r ∧ get z .global .f = some (.object i) ∧ z.checked = p.count := by
  obtain ⟨_,ts,p,toks,parsed,⟨valid,last,directBody⟩,z,s,t,b,done⟩ := accepted
  obtain ⟨i,r,alt,kept⟩ := done.diagnose valid last
  exact ⟨ts,p,z,i,r,toks,parsed,⟨s,t,b,done⟩,alt,kept,(alt.identity valid last (directBody rfl)).symm,(done.observed valid).1⟩

end JsProof.Test262.AnnexScript
