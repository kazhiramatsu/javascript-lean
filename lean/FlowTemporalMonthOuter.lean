import FlowTemporalMonthTurn

/-!
The outer Array iterator stays live across both full inner loops. The final
pull consumes only the done flag. In particular the second pull starts with
the heap extended by the first loop and neither turn closes this iterator.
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
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}
open Iteration (Indexed.Cursor)
open Objects.Iteration Objects.Assignment


def outer (strict : Bool) (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (data : Tables) (era : Bool) (call : Calls S) (hooks : Closing.Hooks S) : CodePair S Unit :=
  (Flow.Counter.right (openIterator r data.outer)).bind fun _ =>
  (Flow.Counter.right (takeValue r data.outer 0)).bind fun x =>
    Flow.Counter.seq (turn strict r p p.a data.base data.first x era call hooks) <|
    (Flow.Counter.right (takeValue r data.outer 1)).bind fun y =>
      Flow.Counter.seq (turn strict r p p.b data.base data.second y era call hooks) <|
      Flow.Counter.right (finish r data.outer)

theorem outer_run (strict : Bool) (live : Live r p w) (h : Vars p e) (ok : Bounds p)
    (left : All p p.a) (right : All p p.b) {data : Tables} {y : V}
    (material : PreparedTable r p w data x y u) :
    ∃ out t, Outer strict p r e w out t ∧ EndState strict p r e w out t ∧
      ∀ era call hooks, Flow.Counter.Trace (outer strict r p data era call hooks) (e,u) () (out,t) := by
  have start := prepared material
  have op := opened (live.tools.keep start.kept) start.iterable
  have before := u.push_preserves (iter r) none
  have a := pull (start.iterable.keep before) (by decide : 0 < 2) (v:=x) rfl
  have ext := World.append before a.2.2.2
  obtain ⟨mid,c,first,run1⟩ := turn_run strict (live.keep (World.append start.kept ext))
    h ok ok.2.2.1 left (row_kept material.a ext)
  have toMid := World.append ext first.kept
  have b := pull (start.iterable.keep toMid) (by decide : 1 < 2) (v:=y) rfl
  have g := World.append toMid b.2.2.2
  obtain ⟨out,z,second,run2⟩ := turn_run strict (live.keep (World.append start.kept g))
    first.fields ok ok.2.2.2 right (row_kept material.b g)
  have toEnd := World.append g second.kept
  have finalStep := end_step (start.iterable.keep toEnd)
  refine ⟨out,pushResult r z .undef true,⟨_,_,_,_,_,_,_,_,_,_,_,start,op,a,first,b,
    second,finalStep⟩,⟨second.fields,second.locals.trans first.locals,second.finalMonth,
    fun src => (second.lexical src).trans (first.lexical src),second.assigned,?_,
    World.append start.kept (World.append toEnd finalStep.2.2)⟩,?_⟩
  · intro src
    obtain ⟨j,n,arr⟩ := second.array src
    exact ⟨j,n,(finalStep.2.2.2 _ _ arr).1⟩
  intro era call hooks
  unfold outer
  refine Flow.Counter.bind_iff.mpr ⟨_,(e,_),Flow.Counter.right_iff.mpr ⟨rfl,open_iff.mpr op⟩,?_⟩
  refine Flow.Counter.bind_iff.mpr ⟨x,(e,_),Flow.Counter.right_iff.mpr ⟨rfl,take_run a⟩,?_⟩
  refine Flow.Counter.seq_iff.mpr ⟨(mid,c),run1 era call hooks,?_⟩
  refine Flow.Counter.bind_iff.mpr ⟨y,(mid,_),Flow.Counter.right_iff.mpr ⟨rfl,take_run b⟩,?_⟩
  exact Flow.Counter.seq_iff.mpr ⟨(out,z),run2 era call hooks,
    Flow.Counter.right_iff.mpr ⟨rfl,finish_run finalStep⟩⟩

end JsProof.Test262.TemporalMonthComposition
