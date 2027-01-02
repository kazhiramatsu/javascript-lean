import FlowTryErrorsTrial
import FlowSeries

/-!
Share the updated realm between trials. Each trial allocates and
throws, handles by reading the name and message, then checks its own
optional cleanup. The list proof covers every intermediate state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryErrorsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World)
open GeneratorMeta (V)
open TryErrors (Trial Invocation Argument ops calls)
open TryFlowComposition (Block Catch Handles Cleans Implements protect)
open Values (Text)
variable {s t : Store} {trial : Trial} {h u : World} {v : V}

open TryErrors (lex parse check)
variable {p q : TryErrors.Program}

def run := Flow.Series.compile step

theorem run_eq (ps : TryErrors.Program) (a : Store) :
    store (run ps) a = TryErrors.run ps a := by
  induction ps generalizing a with
  | nil => rfl
  | cons head tail ih =>
    rw [run,Flow.Series.compile,TryErrors.run]
    apply store_after (step_eq ..)
    intro b; exact ih b

theorem run_iff : Trace (run p) s () t ↔ TryErrors.Trace p s t := by
  rw [Trace,store_trace,run_eq,TryErrors.run_iff]

theorem append : Trace (run (p ++ q)) s () t ↔
    ∃ mid, Trace (run p) s () mid ∧ Trace (run q) mid () t :=
  Flow.Series.trace_append

theorem member (hit : Trace (run p) s () t) (present : trial ∈ p) :
    ∃ a b, Trace (step trial) a () b := by
  obtain ⟨a,b,path⟩ := (run_iff.mp hit).member present
  exact ⟨a,b,step_iff.mpr path⟩

def Observed (ps : TryErrors.Program) := ∃ final, Trace (run ps) {} () final

theorem observed_iff : Observed p ↔ TryErrors.Observed p :=
  exists_congr fun _ => run_iff

theorem check_iff : check p = true ↔ Observed p :=
  TryErrors.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryErrors.Pass strict src := by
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
  TryErrors.replay (pass_iff.mp ok)

end JsProof.Test262.TryErrorsComposition
