import FlowTemporalMonthGuard

/-!
The month counter is assigned one at each row, not declared again.
Any contiguous segment can be split into two VM traces sharing the
counter environment and the heap.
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


def fragment (strict : Bool) (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (row : Row) (tab : ObjectId) (ref : Option ObjectId)
    (era : Bool) (global : Object) (call : Calls S) (m n : Nat) : CodePair S Unit :=
  Flow.Series.compile (iteration strict r p row tab ref era global call) (List.range' m n)

theorem append :
    Flow.Counter.Trace (fragment strict r p row tab ref era global call m (n+k)) (e,w) () (f,t) ↔
    ∃ d u, Flow.Counter.Trace (fragment strict r p row tab ref era global call m n) (e,w) () (d,u) ∧
      Flow.Counter.Trace (fragment strict r p row tab ref era global call (m+n) k) (d,u) () (f,t) := by
  rw [fragment,Flow.Counter.trace_iff,← List.range'_append_1,Flow.Series.append]
  constructor
  · rintro ⟨⟨d,u⟩,one,two⟩
    exact ⟨d,u,Flow.Counter.trace_iff.mpr one,Flow.Counter.trace_iff.mpr two⟩
  · rintro ⟨d,u,one,two⟩
    exact ⟨(d,u),Flow.Counter.trace_iff.mp one,Flow.Counter.trace_iff.mp two⟩

theorem segment (steps : Flow.Counter.Segment strict month (p.stop row)
    (Body strict r p row ref) m n e w f t) (link : Link p row tab ref w)
    (era : Bool) (global : Object) (call : Calls S) :
    Flow.Counter.Trace (fragment strict r p row tab ref era global call m n) (e,w) () (f,t) := by
  induction steps with
  | nil => exact Flow.Counter.trace_iff.mpr .done
  | cons pre body tick _ ih =>
    rw [fragment,List.range'_succ,Flow.Counter.trace_iff,Flow.Series.cons]
    exact ⟨(_,_),Flow.Counter.trace_iff.mp (iterate body link pre tick era global call),
      Flow.Counter.trace_iff.mp (ih (next_link link body))⟩

def loop (strict : Bool) (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (row : Row) (tab : ObjectId) (ref : Option ObjectId)
    (era : Bool) (global : Object) (call : Calls S) : CodePair S Unit :=
  Flow.Counter.seq (Flow.Counter.left (Flow.Counter.edit
    fun env => env.assign (.script strict) month (CountedLoop.value 1))) <|
    Flow.Counter.seq (fragment strict r p row tab ref era global call 1 (p.stop row - 1))
      (test strict p row ref (1 + (p.stop row - 1)) false)

theorem loop_run (run : Inner strict r p row ref e w f t)
    (range : p.range row) (link : Link p row tab ref w)
    (era : Bool) (global : Object) (call : Calls S) :
    Flow.Counter.Trace (loop strict r p row tab ref era global call) (e,w) () (f,t) := by
  obtain ⟨assigned,steps,_,last,_⟩ := run
  have small := Nat.le_trans range.2.2 (by decide : 14 ≤ 2^53)
  obtain ⟨fragment,final⟩ := (Flow.Counter.concrete_iff (Nat.le_of_lt range.2.1) small).mpr steps
  exact Flow.Counter.seq_iff.mpr ⟨(_,w),Flow.Counter.left_iff.mpr
    ⟨Flow.Counter.edit_iff.mpr assigned,rfl⟩,Flow.Counter.seq_iff.mpr
      ⟨(f,t),segment fragment link era global call,test_run last final⟩⟩

end JsProof.Test262.TemporalMonthComposition
