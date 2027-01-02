import FlowJumpBlockProjection
import FlowJumpBlockGuard

/-!
Both editions of declaration instantiation start from their own
initial scope. The VM checks the successful source guard and the full
counter snapshot. The state and log comparison with the independent
projection follows from execution, with no projected input to the VM.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpBlockComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open JumpGroup (Atom successor)
open JumpBlock (Store Scope Home Alias Form Nested Numbers Act instantiate extra
  initial projected innerName outerName)
variable {s t : Store} {x y : CodeBlock} {a b : Act} {r : TryFlow.Result Atom}
  {p : JumpBlock.Program} {f : Form} {enabled : Bool} {v : Nat} {k : Key}

open JumpBlock (lex parse check)

def verify (p : JumpBlock.Program) : Code Store Unit :=
  (run p.form).bind fun
    | .normal (some .undef) =>
      .read fun actual =>
        (conclude p.form.nested p.expected).bind fun
          | .normal (some .undef) =>
            insist actual.data.fits (require (actual.data = p.expected) (.done ()))
          | _ => .blocked "unexpected completion after the final guard"
    | _ => .blocked "unexpected completion before the final guard"

theorem verify_iff :
    Trace (verify p) (start p.form enabled) () t ↔
      ∃ u, Trace (run p.form) (start p.form enabled) (.normal (some .undef)) u ∧
        u.data.fits = true ∧ u.data = p.expected ∧
        Trace (conclude p.form.nested p.expected) u (.normal (some .undef)) t := by
  rw [verify,bind_iff]
  constructor
  · rintro ⟨exit,u,path,next⟩
    obtain ⟨rfl,_⟩ := canonical path
    rw [Trace,trace_iff,effect,← trace_iff,← Trace,bind_iff] at next
    obtain ⟨out,w,cond,endCheck⟩ := next
    have shape : out = .normal (some .undef) := by
      rw [Trace,trace_iff,conclude_eq,JumpBlock.conclude] at cond
      dsimp only at cond
      cases given : (JumpBlock.test p.form.nested u.data p.expected).taken
      · rw [given] at cond
        cases cond;rfl
      · rw [given] at cond;cases cond
    cases shape
    change Trace (insist u.data.fits (require (u.data = p.expected) (.done ()))) w () t at endCheck
    rw [Trace,trace_iff,test] at endCheck
    cases fits : u.data.fits with
    | false => rw [fits] at endCheck;cases endCheck
    | true =>
      rw [fits] at endCheck
      have test : Flow.Runs machine (require (u.data = p.expected) (.done ())) w () t :=
        runs_iff.mpr endCheck
      obtain ⟨same,done⟩ := require_iff.mp test
      cases (Flow.Runs.done_iff.mp done).2
      exact ⟨u,path,fits,same,cond⟩
  · rintro ⟨u,path,fits,same,cond⟩
    refine ⟨_,_,path,?_⟩
    rw [Trace,trace_iff,effect,← trace_iff,← Trace]
    refine bind_iff.mpr ⟨_,_,cond,?_⟩
    change Trace (insist u.data.fits (require (u.data = p.expected) (.done ()))) t () t
    rw [fits,insist,ite_eq_left rfl,Flow.Linear.require,ite_eq_left same]
    exact done_iff.mpr ⟨rfl,rfl⟩

theorem scenario_iff :
    (∃ t, Trace (verify p) (start p.form enabled) () t) ↔ JumpBlock.Scenario p enabled := by
  constructor
  · rintro ⟨t,path⟩
    obtain ⟨u,hit,fits,same,last⟩ := verify_iff.mp path
    cases (canonical hit).2
    cases (unique last (matched same p.form.nested)).2
    have cond := (conclude_eq p.form.nested p.expected _).symm.trans (trace_iff.mp last)
    exact ⟨run_iff.mp hit,fits,same,JumpBlock.matched fits same,cond,
      JumpBlock.scoped_result _ _⟩
  · rintro ⟨first,fits,same,_,last,_⟩
    exact ⟨_,verify_iff.mpr ⟨_,run_iff.mpr first,fits,same,
      trace_iff.mpr ((conclude_eq _ _ _).trans last)⟩⟩

def Observed (p : JumpBlock.Program) := ∀ strict annex,
  ∃ t, Trace (verify p) (start p.form (extra strict annex)) () t

theorem observed_iff : Observed p ↔ JumpBlock.Observed p :=
  forall_congr' fun _ => forall_congr' fun _ => scenario_iff

theorem check_iff : check p = true ↔ Observed p :=
  JumpBlock.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ JumpBlock.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  JumpBlock.replay (pass_iff.mp ok)

end JsProof.Test262.JumpBlockComposition
