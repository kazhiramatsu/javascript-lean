import FlowTemporalMonthHead

/-!
A row closes its destructuring iterator, installs the resulting year,
runs every counted month, then restores the previous lexical environment.
The manufactured iterator results and Temporal objects remain allocated.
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


def turn (strict : Bool) (r : TemporalMonth.Realm) (p : TemporalMonth.Program) (row : Row)
    (tab : ObjectId) (ref : Option ObjectId) (x : V) (era : Bool) (call : Calls S)
    (hooks : Closing.Hooks S) : CodePair S Unit :=
  .read fun state => (Flow.Counter.right (unpack r p ref x hooks)).bind fun val =>
    Flow.Counter.seq (Flow.Counter.left (activate strict p ref val)) <|
      Flow.Counter.seq (loop strict r p row tab ref era state.1.target call) <|
      Flow.Counter.left (pop state.1)

theorem turn_run (strict : Bool) (live : Live r p w) (h : Vars p e)
    (ok : Bounds p) (fit : p.range row) (every : All p row) (arg : RowAt r p row tab ref w x) :
    ∃ out t, Turn strict p r row x e w out t ∧ ∀ era call hooks,
      Flow.Counter.Trace (turn strict r p row tab ref x era call hooks) (e,w) () (out,t) := by
  obtain ⟨u,unpacked,bound,link,pre,get⟩ := unpack_run live.tools arg
  obtain ⟨active,entered⟩ := head strict h bound
  obtain ⟨_,_,initialized⟩ := entered.2.2.1
  obtain ⟨after,t,looped⟩ := inner strict (live.keep pre) ok fit every bound
    (env:=active) entered.2.2.1.1 initialized
  obtain ⟨vars,counter,lexical,numeric,cells⟩ := entered.2.2.2 after looped.2.2.1
  refine ⟨leave e after,t,⟨⟨_,_,_,_,unpacked,entered,looped,rfl⟩,vars,rfl,counter,
    lexical,numeric,?_,World.append pre looped.2.2.2.2⟩,?_⟩
  · intro src
    obtain ⟨j,eq,arr⟩ := array_bound looped.2.2.2.1.1 src
    exact ⟨j,cells src j eq,arr⟩
  intro era call hooks
  rw [turn,Flow.Counter.trace_iff,Flow.Runs.read_iff,← Flow.Counter.trace_iff]
  exact Flow.Counter.bind_iff.mpr ⟨_,(e,u),Flow.Counter.right_iff.mpr ⟨rfl,get hooks⟩,
    Flow.Counter.seq_iff.mpr ⟨(active,u),Flow.Counter.left_iff.mpr ⟨active_run entered,rfl⟩,
      Flow.Counter.seq_iff.mpr ⟨(after,t),loop_run looped fit link era e.target call,
      Flow.Counter.left_iff.mpr ⟨pop_run e after,rfl⟩⟩⟩⟩

end JsProof.Test262.TemporalMonthComposition
