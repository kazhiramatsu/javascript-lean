import FlowBlockAbruptChain

/-!
The optional ReferenceError check and all catches run for arbitrary
initial memory and prior log. The final value and full event history
are fixed by the syntax, with no events from skipped code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockAbruptComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open ForOf.Lexical (Atom)
open Completions (Scalar)
open ReturnFlowComposition (follow follow_eq)
open TryFlowComposition (Implements protect protect_eq)
open BlockAbrupt (Body Log Test Entry)
variable {s t : Log} {b : Body} {v : Scalar} {ts ys : List Test} {p : BlockAbrupt.Program}

open BlockAbrupt (lex parse check history initial)
def run (strict : Bool) (mem : LexicalInit.Store) (p : BlockAbrupt.Program) : Work :=
  (start strict p.probe mem).bind fun _ => chain p.tests

def Observed (p : BlockAbrupt.Program) :=
  ∀ strict mem s, Trace (run strict mem p) s (.normal (some .undef))
    (history p.tests (initial p.probe s))

theorem observed_iff : Observed p ↔ BlockAbrupt.Observed p := by
  constructor
  · intro ok
    refine ⟨fun _ => BlockAbrupt.unresolved,?_⟩
    intro log
    obtain ⟨m,probe,rest⟩ := then_iff.mp (ok false [] log)
    obtain rfl := (unique probe (start_trace false p.probe [] log)).2
    exact (chain_eq _ _).symm.trans (trace_iff.mp rest)
  · intro ok mode mem log
    exact then_iff.mpr ⟨_,start_trace mode p.probe mem log,
      trace_iff.mpr ((chain_eq _ _).trans (ok.normal log))⟩

theorem check_iff : check p = true ↔ Observed p :=
  BlockAbrupt.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ BlockAbrupt.Pass strict src := by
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
  BlockAbrupt.replay (pass_iff.mp ok)

end JsProof.Test262.BlockAbruptComposition
