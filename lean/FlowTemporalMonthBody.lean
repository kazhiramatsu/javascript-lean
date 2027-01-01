import FlowTemporalMonthExpected

/-!
The body following a successful guard executes from, creates
the local date binding, compares the observed width against an independently
read expected value, and evaluates the diagnostic string before the assertion.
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


def equal : V → V → Bool
  | .primitive (.number x),.primitive (.number y) => x.sameValue y
  | _,_ => false

def body (strict : Bool) (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (row : Row) (tab : ObjectId) (ref : Option ObjectId)
    (era : Bool) (global : Object) (call : Calls S) (m : Nat) : Code S Unit :=
  (build strict r p row.year m era).bind fun i =>
      seq (binding strict global "date" i) <|
        (actual r p i row.year m).bind fun got =>
          (expected p row tab ref m).bind fun rhs =>
            seq (printDate r p i row.year m call) (ensure (equal got rhs))

theorem next_link (link : Link p row tab ref w) (step : Body strict r p row ref m w t) :
    Link p row tab ref t := by
  obtain ⟨_,_,_,made,_⟩ := step.executes
  exact keep link made.preserved

theorem body_run (step : Body strict r p row ref m w t) (link : Link p row tab ref w)
    (era : Bool) (global : Object) (call : Calls S) :
    Trace (body strict r p row tab ref era global call m) w () t := by
  obtain ⟨i,n,b,made,assigned,got,ev,msg,same⟩ := step.executes
  refine trace_iff.mpr (Flow.Runs.bind_iff.mpr ⟨i,t,trace_iff.mp (build_run made era),
      seq_iff.mpr ⟨t,binding_iff.mpr ⟨assigned,rfl⟩,?_⟩⟩)
  refine Flow.Runs.bind_iff.mpr ⟨indexValue n,t,trace_iff.mp (actual_run made got),
    Flow.Runs.bind_iff.mpr ⟨indexValue b,t,trace_iff.mp (expected_run (keep link made.preserved) ev),
      seq_iff.mpr ⟨t,trace_iff.mp (print_run msg call),ensure_iff.mpr ⟨?_,rfl⟩⟩⟩⟩
  exact same

end JsProof.Test262.TemporalMonthComposition
