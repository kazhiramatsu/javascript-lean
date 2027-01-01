import FlowTypedSearchComplete
import FlowTypedColumnPrepare
import Test262TypedSearchNaN

/-!
Every admissible payload choice is preserved. A non-admissible choice
is mapped to the canonical words, so quantification over the shared
factory environment has no precondition that depends on another row.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchNaNComposition
open Objects Flow.Linear TypedSearchNaN
open TypedArrays (Element)
open TypedArrayFamily (Features Visits Factory)
open ByteConversions (Column)
open DataViewFlow (Trace)
open DataViews (History Encoding Admits)
open TypedColumnPlans (prepare prepared_iff)
open TypedSearchComposition (Env Ready execute execute_iff queries_iff unique)
variable {e : Element} {f : Factory} {le half : Bool} {flags : Features}
  {pick : Encoding} {log : History} {ys : Column} {env : Env}
  {b : Batch} {p : TypedSearchNaN.Program} {strict : Bool}


def allowed (pick : Encoding) (log : History) :=
  log.all fun w => decide ((w.variableNaN = false → pick w = w.word) ∧
    (w.variableNaN = true →
      w.format.decode (pick w % 256^w.span.width) = .primitive (.number .nan)))

theorem allowed_iff : allowed pick log = true ↔ Admits pick log := by
  rw [allowed,Values.checked_all]
  exact ⟨fun ok w m => of_decide_eq_true (ok w m),
    fun ok w m => decide_eq_true (ok w m)⟩

def choose (pick : Encoding) (log : History) : Encoding :=
  if allowed pick log then pick else DataViews.Update.word

theorem unchanged (ok : Admits pick log) : choose pick log = pick :=
  ite_eq_left (allowed_iff.mpr ok)

theorem permitted (ok : Trace (prepare b.raw e f le) () (ys,log) ()) (pick : Encoding) :
    Admits (choose pick log) log := by
  rw [choose]
  split
  · exact allowed_iff.mp (by assumption)
  · exact TypedColumnPlans.nonvacuous ok

def view (b : Batch) (e : Element) (f : Factory) (le : Bool) (pick : Encoding) (log : History) :=
  TypedColumn.image true b.raw e f le (choose pick log) log

def callback (b : Batch) (le : Bool) (pair : Encoding × Env) (f : Factory)
    (e : Element) : Code Unit Unit :=
  (prepare b.raw e f le).bind fun out =>
    execute pair.2 (view b e f le pair.1 out.2) out.1 false b.calls

theorem callback_iff :
    Trace (callback b le (pick,env) f e) () () () ↔
      ∃ ys log, Trace (prepare b.raw e f le) () (ys,log) () ∧
        Trace (execute env (view b e f le pick log) ys false b.calls) () () () := by
  rw [Trace,Flow.VM.execution_iff,callback,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨ys,log⟩,⟨⟩,start,finish⟩
    exact ⟨ys,log,Flow.VM.execution_iff.mpr start,Flow.VM.execution_iff.mpr finish⟩
  · rintro ⟨ys,log,start,finish⟩
    exact ⟨(ys,log),(),Flow.VM.execution_iff.mp start,Flow.VM.execution_iff.mp finish⟩

end JsProof.Test262.TypedSearchNaNComposition
