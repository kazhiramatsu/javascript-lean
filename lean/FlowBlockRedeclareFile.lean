import FlowBlockRedeclareRun

/-!
The source replay keeps the original caller mode and requires both
executions. The computed final state is unique, so the installed
property and absence of the other names follow from execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockRedeclareComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open GeneratorMeta (V key)
open BlockRedeclare (ScriptState fnValue data post own expected leaked expectedResult clause)
open Completions (Scalar)
open Completions.Flow (Clause)
variable {s t u : ScriptState} {strict fallback : Bool} {x : String}
  {p : BlockRedeclare.Program} {v : Scalar}

open BlockRedeclare (lex parse check)
def Observed (p : BlockRedeclare.Program) :=
  ∀ strict, ∃ v t, Trace (run strict p) origin v t

theorem observed_iff : Observed p ↔ ∀ strict, BlockRedeclare.Trace strict p := by
  constructor
  · intro ok mode
    obtain ⟨v,t,path⟩ := ok mode
    obtain ⟨rfl,rfl,installed,absent⟩ := postcondition path
    exact ⟨(run_iff.mp path).1,installed,absent,(run_iff.mp path).2⟩
  · intro ok mode
    exact ⟨_,_,run_iff.mpr ⟨(ok mode).evaluated,(ok mode).output⟩⟩

theorem check_iff : check p = true ↔ Observed p :=
  BlockRedeclare.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ BlockRedeclare.Pass strict src := by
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
  BlockRedeclare.replay (pass_iff.mp ok)

end JsProof.Test262.BlockRedeclareComposition
