import Test262AnnexBarrierRead

/-!
A successful original Script necessarily ran the right probes for its surrounding lexical context and returned the expected value from the selected function in a simple catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBarrier
open Values (Text)
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get)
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

theorem Run.classified (done : Run p s u v t) : p.plan = .missing ↔ p.scope ≠ .simple := by
  constructor
  · intro eq simple
    have before := done.before
    rw [eq] at before
    cases before with
    | cons h =>
      cases h with
      | throws why =>
        cases why with
        | unbound no => cases no.no_value.symm.trans (done.exposed simple).1.read
  · intro blocked
    have before := done.before
    cases plan : p.plan with
    | missing => rfl
    | updated result =>
      rw [plan] at before
      cases before with
      | cons h =>
        cases h with
        | compare cmp =>
          obtain ⟨_,read,_⟩ := cmp
          cases (done.hidden blocked).1.read.symm.trans read

theorem Run.result (done : Run p s u v t) (update : p.plan = .updated rhs) :
    p.scope = .simple ∧ p.block.result.value = rhs.value := by
  have simple : p.scope = .simple := by
    have forced : p.scope ≠ .simple → False := by
      intro blocked
      cases (done.classified.mpr blocked).symm.trans update
    cases h : p.scope <;> first | rfl | exact False.elim (forced (by rw [h]; intro eq; cases eq))
  have after := done.after
  rw [update] at after
  obtain ⟨_,cell,returns⟩ := done.exposed simple
  refine ⟨simple,?_⟩
  cases after with
  | cons _ rest =>
    cases rest with
    | cons last endObs =>
      cases endObs
      cases last with
      | compare cmp =>
        obtain ⟨x,read,call⟩ := cmp
        have eq := Option.some.inj (cell.read.symm.trans read)
        subst x
        exact Option.some.inj (returns.symm.trans call)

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

theorem Pass.observes (accepted : Pass strict src) :
    ∃ ts p s u v t, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Run p s u v t ∧ t.checked = p.plan.count ∧
      (p.plan = .missing ↔ p.scope ≠ .simple) ∧
      (∀ result, p.plan = .updated result → p.block.result.value = result.value) ∧
      Cell p.home .alternate t
        (if Name.alternate ∈ p.block.form.declarations then some .undef else none) := by
  obtain ⟨_,ts,p,toks,parsed,t,s,u,v,done⟩ := accepted
  exact ⟨ts,p,s,u,v,t,toks,parsed,done,done.count,done.classified,
    fun _ eq => (done.result eq).2,done.alternate⟩

end JsProof.Test262.AnnexBarrier
