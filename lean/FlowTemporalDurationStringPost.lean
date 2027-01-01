import FlowTemporalDurationStringRun

/-!
A prefix preserves all earlier objects and their slots, the next-symbol
counter, coherent temporal records, and exact references. Prefixes beginning
with no bindings thus resolve every later name to its own declaration.
The location lemmas from ShiftSeries use only the base realm of the host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationStringComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Argument Call Query Statement Make Stored Ambient Expect Observed
  Converted Invocation Epoch Left Compared Env fresh reserve Answer Runs Locals)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}
  {p : TemporalDurationString.Program} {q : Query} {arg : Argument} {op : Call}
open TemporalShiftSeries (Locations put)
variable {loc : Locations} {flag : Bool} {items rest : List Statement}
variable {item : Statement}
variable {state dest : Bindings}

private def view (r : Realm) : TemporalShiftSeries.Host := ⟨r,r.fn,fun _ => r.fn,fun _ => r.fn⟩

def allocations : Statement → Nat
  | .bind .. => 1
  | .observe q => cost q.call

def count : List Statement → Nat
  | [] => 0
  | item::xs => allocations item + count xs

def Keeps (r : Realm) (state dest : Bindings) (w t : World S) :=
  (World.Coherent r.prototype w → World.Coherent r.prototype t) ∧
    (Exact r w state.env state.loc → Exact r t dest.env dest.loc)

theorem step_post (step : Step strict helper r s state w item dest t) :
    Frame w t (allocations item) ∧ Keeps r state dest w t := by
  cases step with
  | bind _ _ _ _ made =>
    have frame := (allocation_frame made).2
    refine ⟨frame,made.coherent,?_⟩
    intro exactAt
    have live : TemporalShiftSeries.Locals (view r) w state.env state.loc := exactAt
    exact (live.keep frame.extendsHeap).push _ (TemporalDurationString.stored made.created)
  | observe answer reserved =>
    have frame := answer_frame answer
    refine ⟨frame,answer.coherent,?_⟩
    intro exactAt
    have live : TemporalShiftSeries.Locals (view r) w state.env state.loc := exactAt
    exact (live.keep frame.extendsHeap).used reserved

theorem post (run : Segment strict helper r s state items w dest t) :
    Frame w t (count items) ∧ Keeps r state dest w t := by
  induction items generalizing w state with
  | nil =>
    cases TemporalWorld.trace_iff.mp run
    exact ⟨stationary _,id,id⟩
  | cons item xs ih =>
    obtain ⟨_,_,step,tail⟩ := cons_iff.mp run
    obtain ⟨one,a,b⟩ := step_post step
    obtain ⟨rest,c,d⟩ := ih tail
    exact ⟨combine one rest,fun old => c (a old),fun old => d (b old)⟩

theorem after_prefix (run : Segment strict helper r s state items w dest t)
    (start : Exact r w state.env state.loc) :
    Flow.Runs sys (resolve r dest.env dest.loc name) t (x,i) u ↔
    TemporalDurationString.lookup dest.env name = some x ∧ dest.loc name = i ∧ t = u :=
  resolved_at ((post run).2.2 start)

theorem frame (run : Executes strict helper r s state items w t) :
    Frame w t (count items) := by
  obtain ⟨_,portion,_⟩ := finished.mp run
  exact (post portion).1

def initial : Bindings := ⟨false,[],fun _ => 0⟩

theorem exact_initial : Exact r w initial.env initial.loc := by
  intro n x found
  cases found

theorem complete (run : Executes strict helper r s initial items w t) (live : Ambient r s w)
    (ok : World.Coherent r.prototype w) :
    Ambient r s t ∧ World.Coherent r.prototype t ∧
      ∃ dest, Segment strict helper r s initial items w dest t ∧ dest.seen = true ∧
        Exact r t dest.env dest.loc := by
  obtain ⟨dest,portion,seen⟩ := finished.mp run
  obtain ⟨frame,coherent,exactAt⟩ := post portion
  exact ⟨live.keep frame.extendsHeap,coherent ok,dest,portion,seen,exactAt exact_initial⟩

end JsProof.Test262.TemporalDurationStringComposition
