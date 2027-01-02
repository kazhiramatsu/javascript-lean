import FlowTryFunctionCaller
import Test262TryFunction

/-!
The complete nonempty row sequence must reach a comparison and finish
cleanly. Prefix splitting preserves every store field. The final zero
failure count implies the same count after every protected call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryFunctionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryLoop (Store Scope)
open TryLoopComposition (Statement Atom Represents simple simple_eq follow follow_eq build builds
  handler handles finalizer cleans put)
open TryFunction (Instruction Body Caller Answer Row)
variable {s t : Store} {r : Row} {b : Body} {answer : Answer} {rs us : List Row}

def series := Flow.Series.compile row

theorem series_eq (rs s) : store (series rs) s = TryFunction.rows rs s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [series,Flow.Series.compile,store_then,row_eq,TryFunction.rows]
    exact continue_eq ih

theorem series_iff : Trace (series rs) s () t ↔ TryFunction.Runs rs s t := by
  rw [Trace,store_trace,series_eq,TryFunction.rows_iff]

theorem series_append : Trace (series (rs ++ us)) s () t ↔
    ∃ u, Trace (series rs) s () u ∧ Trace (series us) u () t :=
  Flow.Series.trace_append

theorem every_call (run : Trace (series rs) s () t) (clean : t.failed = 0) :
    ∀ r ∈ rs, ∃ z a u, Trace (invoke r.body) (r.pre z) a u ∧
      r.caller.matchesResult a = true ∧ u.failed = 0 := by
  intro item mem
  obtain ⟨z,a,u,ran,ok⟩ := (series_iff.mp run).every_call clean item mem
  exact ⟨z,a,u,invoke_iff.mpr ran,ok⟩

open TryFunction (lex parse check)
variable {p : TryFunction.Program}

def Observed (p : TryFunction.Program) :=
  ∃ t, Trace (series (p.first::p.rest)) {} () t ∧ 0 < t.compared ∧ t.failed = 0

theorem observed_iff : Observed p ↔ TryFunction.Observed p :=
  exists_congr fun _ => and_congr series_iff Iff.rfl

theorem check_iff : check p = true ↔ Observed p :=
  TryFunction.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryFunction.Pass strict src := by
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
  TryFunction.replay (pass_iff.mp ok)

end JsProof.Test262.TryFunctionComposition
