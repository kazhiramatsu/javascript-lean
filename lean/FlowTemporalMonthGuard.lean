import FlowTemporalMonthBody

/-!
Read the script counter first, read length where requested, then evaluate
the exact binary64 comparison. Reuse the same sequence for the final false
comparison. A successful body executes before the counter increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}


abbrev CodePair (S A : Type) := Flow.Counter.Code (Env × World S) A

def test (strict : Bool) (p : TemporalMonth.Program) (row : Row) (ref : Option ObjectId)
    (m : Nat) (continueLoop : Bool) : CodePair S Unit :=
  Flow.Counter.seq (Flow.Counter.left (Flow.Counter.see strict month (CountedLoop.value m))) <|
    Flow.Counter.seq (Flow.Counter.right (limit p row ref)) <|
      Flow.Counter.left (Flow.Counter.ensure
        (decide (CountedLoop.compare m (p.stop row) = continueLoop)))

theorem test_run {ok : Bool} (len : Length r p row w ref)
    (condition : Flow.Counter.Trace (Flow.Counter.test strict month (p.stop row) m ok) e () e) :
    Flow.Counter.Trace (test strict p row ref m ok) (e,w) () (e,w) := by
  obtain ⟨read,comparison,_⟩ := Flow.Counter.test_iff.mp condition
  exact Flow.Counter.seq_iff.mpr ⟨(e,w),Flow.Counter.left_iff.mpr
    ⟨Flow.Counter.see_iff.mpr ⟨read,rfl⟩,rfl⟩,Flow.Counter.seq_iff.mpr
      ⟨(e,w),Flow.Counter.right_iff.mpr ⟨rfl,limit_run len⟩,Flow.Counter.left_iff.mpr
        ⟨Flow.Counter.ensure_iff.mpr ⟨decide_eq_true comparison,rfl⟩,rfl⟩⟩⟩

def iteration (strict : Bool) (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (row : Row) (tab : ObjectId) (ref : Option ObjectId)
    (era : Bool) (global : Object) (call : Calls S) (m : Nat) : CodePair S Unit :=
  Flow.Counter.seq (test strict p row ref m true) <|
    Flow.Counter.seq (Flow.Counter.right (body strict r p row tab ref era global call m)) <|
      Flow.Counter.left (Flow.Counter.tick strict month m)

theorem iterate (step : Body strict r p row ref m w t) (link : Link p row tab ref w)
    (condition : Flow.Counter.Trace (Flow.Counter.test strict month (p.stop row) m true) e () e)
    (update : Flow.Counter.Trace (Flow.Counter.tick strict month m) e () f)
    (era : Bool) (global : Object) (call : Calls S) :
    Flow.Counter.Trace (iteration strict r p row tab ref era global call m) (e,w) () (f,t) :=
  Flow.Counter.seq_iff.mpr ⟨(e,w),test_run step.guardRead condition,Flow.Counter.seq_iff.mpr
    ⟨(e,t),Flow.Counter.right_iff.mpr ⟨rfl,body_run step link era global call⟩,
      Flow.Counter.left_iff.mpr ⟨update,rfl⟩⟩⟩

end JsProof.Test262.TemporalMonthComposition
