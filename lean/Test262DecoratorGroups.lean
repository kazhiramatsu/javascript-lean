import Test262DecoratorGroupsRun

/-!
The six noStrict yield scripts are explicitly diagnostic. Acceptance in their profile entails a draft early error and successful execution only under the stated counterfactual exemption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
def Profile.diagnostic : Profile → Bool
  | .yieldCase => true
  | _ => false

def gate (q : Profile) (p : Program) : Bool :=
  decide (p.profile = q) && decide (p.error false false = q.diagnostic) &&
  decide (p.error true false = q.diagnostic) && !p.error false true

def approved (q : Profile) (p : Program) : Bool :=
  gate q p && (execute p).isSome

def Runs (q : Profile) (p : Program) : Prop :=
  p.profile = q ∧ p.error false false = q.diagnostic ∧ p.error true false = q.diagnostic ∧
  p.error false true = false ∧ ∃ r, Executed p r

theorem approved_iff {q p} : approved q p = true ↔ Runs q p := by
  unfold approved gate Runs
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,h⟩
    cases e : execute p with
    | none => rw [e] at h; cases h
    | some r => exact ⟨a,b,c,d,r,execute_iff.mp e⟩
  · rintro ⟨a,b,c,d,r,k⟩
    refine ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,?_⟩
    rw [execute_iff.mpr k]
    rfl

theorem Runs.normal (run : Runs q p) (profile : q.diagnostic = false) (strict : Bool) :
    ∃ r, scriptRun strict false p = some (.normal (ScriptValue strict) r) ∧
      r.history.map expressionOf = p.applications ∧ r.state.owner = none := by
  obtain ⟨_,a,b,_,r,executed⟩ := run
  refine ⟨r,script_ok ?_ executed,executed.trace⟩
  cases strict
  · exact a.trans profile
  · exact b.trans profile

theorem Runs.diagnosis (run : Runs .yieldCase p) :
    scriptRun false false p = some .syntaxError ∧
    ∃ r, scriptRun false true p = some (.normal .undef r) ∧
      r.history.map expressionOf = p.applications ∧ r.state.owner = none := by
  obtain ⟨_,a,_,exempt,r,executed⟩ := run
  exact ⟨early a,r,script_ok exempt executed,executed.trace⟩

def Pass (profile : Profile) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs profile p

theorem verified {raw header body : String} {ts p profile}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved profile p = true) (strict : Bool) :
    Pass profile strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass q strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved q p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

theorem Pass.normal (ok : Pass q strict source) (regular : q.diagnostic = false) :
    ∃ ts p r, LexedWith lex strict source ts ∧ parse ts = some p ∧
      scriptRun strict false p = some (.normal (ScriptValue strict) r) ∧
      r.history.map expressionOf = p.applications ∧ r.state.owner = none := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  obtain ⟨r,h⟩ := checked.normal regular strict
  exact ⟨ts,p,r,spelling,read,h⟩

theorem Pass.diagnosis (ok : Pass .yieldCase false source) :
    ∃ ts p, LexedWith lex false source ts ∧ parse ts = some p ∧
      scriptRun false false p = some .syntaxError ∧
      ∃ r, scriptRun false true p = some (.normal .undef r) ∧
        r.history.map expressionOf = p.applications ∧ r.state.owner = none := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,checked.diagnosis⟩

end JsProof.Test262.DecoratorGroups
