import Test262AnnexCaptureRead

/-!
The matched complete Script establishes all three assertions and the actual change of the stored binding. The surviving reference additionally admits arbitrarily many further invocations, which are a proved continuation property and not extra Test262 assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCapture
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)
open AnnexParameter (Slot store Stored stored_iff assertValue asserted_iff)
open AnnexScript (Saved)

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
    ∃ ts p z x a b, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs p z ∧
    Effects p x a b z ∧
    ∀ count, ∃ later, Repeat p.home p.assigned p.block.result.value count z later ∧
      Live p.home later p.block.result.value (num p.assigned) (num p.assigned) ∧
      later.ref = z.ref ∧ later.cell = num p.assigned ∧ later.state.checked = 3 := by
  obtain ⟨_,ts,p,toks,parsed,z,run⟩ := ok
  obtain ⟨x,a,b,observed⟩ := run.observed
  exact ⟨ts,p,z,x,a,b,toks,parsed,run,observed,run.reusable⟩

end JsProof.Test262.AnnexCapture
