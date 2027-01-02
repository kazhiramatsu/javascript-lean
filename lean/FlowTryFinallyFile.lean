import FlowTryFinallyBody
import FlowLinearIsolate
import Test262TryFinally

/-!
One VM series receives the poststate log of each preceding row.
Every suffix starts with fresh counters but retains all effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryFinallyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlowComposition (Block)
open TryFinally (Store Body Payload Row)
variable {s t : Store} {r : Row} {b : Body} {answer : Except Payload Payload}
  {xs ys : List TryFinally.Effect} {rs us : List Row}

def row (r : Row) : Code (List TryFinally.Effect) Unit :=
  .read fun log => (isolate (TryFinally.reset log) (validate r)).bind
    fun pair => .write pair.2.log (.done ())

theorem row_eq (r log) : store (row r) log = (Row.checked r log).map Store.log := by
  rw [row,store,effect,sequence,isolate_eq,store_effect (validate r),validate_eq]
  cases r.checked log <;> rfl

def series := Flow.Series.compile row

theorem series_eq (rs xs) : store (series rs) xs = TryFinally.rows rs xs := by
  induction rs generalizing xs with
  | nil => rfl
  | cons item rest ih =>
    rw [series,Flow.Series.compile,store_then,row_eq,TryFinally.rows]
    cases item.checked xs with
    | none => rfl
    | some t => exact ih _

theorem series_iff : Trace (series rs) xs () ys ↔ TryFinally.Runs rs xs ys := by
  rw [Trace,store_trace,series_eq,TryFinally.rows_iff]

theorem series_append : Trace (series (rs ++ us)) xs () ys ↔
    ∃ log, Trace (series rs) xs () log ∧ Trace (series us) log () ys :=
  Flow.Series.trace_append

open TryFinally (lex parse check)
variable {p : TryFinally.Program}

def Observed (p : TryFinally.Program) := ∃ log, Trace (series (p.first::p.rest)) [] () log

theorem observed_iff : Observed p ↔ TryFinally.Observed p :=
  exists_congr fun _ => series_iff

theorem check_iff : check p = true ↔ Observed p :=
  TryFinally.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryFinally.Pass strict src := by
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
  TryFinally.replay (pass_iff.mp ok)

end JsProof.Test262.TryFinallyComposition
