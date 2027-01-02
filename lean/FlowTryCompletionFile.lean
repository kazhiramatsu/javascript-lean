import FlowTryCompletionRun
import FlowLinearQueryChecks

/-!
The direct eval probes preserve each complete input. A fresh local
store for each probe prevents catch flags from leaking across a split.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryCompletionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow protect)
open Values (Datum)
open GeneratorMeta (V)
open TryCompletion (Attempt Transfer Probe base xKey hooks)
variable {s t : World} {q : Probe} {r : TryFlow.Result V}

open TryCompletion (lex parse check)
variable {p xs ys : TryCompletion.Program}

theorem probe_iff : Trace (probe q) () () () ↔ q.Checked := by
  rw [Trace,Query.trace,probe_eq,← TryCompletion.evaluate_iff]
  cases q.evaluate with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some b =>
    cases b with
    | false => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
    | true => exact ⟨fun _ => rfl,fun _ => rfl⟩

def Observed (p : TryCompletion.Program) := Trace (Flow.Series.compile probe p) () () ()

theorem append : Observed (xs ++ ys) ↔ Observed xs ∧ Observed ys := by
  rw [Observed,Trace,Flow.Series.trace_append]
  exact ⟨fun ⟨⟨⟩,a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨(),a,b⟩⟩

theorem observed_iff : Observed p ↔ TryCompletion.Observed p := by
  induction p with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons q rest ih =>
    change Trace (Flow.Series.compile probe (q::rest)) () () () ↔ _
    rw [Flow.Series.compile,then_iff]
    constructor
    · rintro ⟨⟨⟩,head,tail⟩ u mem
      cases mem with
      | head => exact probe_iff.mp head
      | tail _ hit => exact ih.mp tail _ hit
    · intro ok
      exact ⟨(),probe_iff.mpr (ok _ (.head _)),ih.mpr fun _ hit => ok _ (.tail _ hit)⟩

theorem check_iff : check p = true ↔ Observed p :=
  TryCompletion.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryCompletion.Pass strict src := by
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
  TryCompletion.replay (pass_iff.mp ok)

end JsProof.Test262.TryCompletionComposition
