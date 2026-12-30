import Test262SmStrictControlEval

/-!
Direct eval transfers a boolean or undefined, or raises the proved strict early error. Evaluation transports to every incoming framed state, which allows repeated calls without discarding a previous allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictControl
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)

open SmStrictSyntax (Oracle Recognized compiled checkAll Verified)
open GeneratorMeta (flag repack)

def expectations : Probe → EvalResult.Completion → Bool
  | .normally,.normal _ => true
  | .raised,.syntaxError => true
  | .trueValue,.normal v => Properties.same v (flag true)
  | _,_ => false

def base := WithCapture.make [] []
def evaluateProbe (q : Request) : Option Bool := do
  let (c,_) ← perform q.code base
  pure (expectations q.test c)

theorem rebase {s w c t} (done : perform s w = some (c,t)) (other : World) :
    ∃ u, Performed s other c u ∧ u.chain = other.chain := by
  obtain ⟨_,f,decoded,steps⟩ := performed done
  have h := SmStrictSyntax.decoded_iff.mpr decoded
  have go : ∀ v, engine.parse s = some v ↔ asEval f = some v := by
    intro v
    change (analyze form s).bind asEval = some v ↔ _
    rw [h]; rfl
  rcases steps with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨atTop,result,rfl,_⟩
  · exact ⟨_,.invalid (text := s) rfl rfl ((go _).mpr rfl),rfl⟩
  · exact ⟨boxState other,.complete (text := s) (c := .normal .undef)
      (directive := false) (body := .scoped) rfl rfl ((go _).mpr rfl) rfl,rfl⟩
  · obtain ⟨outer,site,term⟩ := f
    cases atTop; cases result
    cases outer <;>
      exact ⟨objectCall other,.complete (text := s) (c := .normal (flag true))
      (directive := _) (body := .value) rfl rfl ((go _).mpr rfl) rfl,rfl⟩

def oracle : Oracle := fun q => if q.test.evaluates then evaluateProbe q
  else compiled form Form.invalid q

def Checked (q : Request) :=
  if q.test.evaluates then
    ∃ c, expectations q.test c = true ∧ ∀ s, ∃ u, Performed q.code s c u ∧ u.chain = s.chain
  else Recognized form Form.Legal q

theorem correct (q : Request) : oracle q = some true ↔ Checked q := by
  unfold oracle Checked
  split
  · constructor
    · intro yes
      obtain ⟨⟨c,u⟩,run,observed⟩ := unpack yes
      exact ⟨c,Option.some.inj observed,rebase run⟩
    · rintro ⟨c,hit,all⟩
      obtain ⟨u,step,_⟩ := all base
      exact repack (show perform q.code base = some (c,u) from EvalResult.perform_iff.mpr step)
        (congrArg some hit)
  · exact SmStrictSyntax.recognized_iff legal_iff q

def approved := checkAll oracle
def Runs := Verified Checked

theorem approved_iff {p : Program} : approved p = true ↔ Runs p :=
  SmStrictSyntax.verified_iff correct

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩


theorem Pass.every {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p ≠ [] ∧
      ∀ r ∈ SmStrictSyntax.requested p, Checked r := by
  obtain ⟨ts,p,spelling,read,more,_,steps⟩ := ok
  exact ⟨ts,p,spelling,read,more,steps.each⟩

end JsProof.Test262.SmStrictControl
