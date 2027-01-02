import FlowEvalCellsReturn
import FlowEvalTransfer
import Test262EvalCellsExecute

/-!
Execute a direct eval whose declaration must target the caller's record.
The saved initial property is checked after every body effect, including
the temporary escape of a function. The transfer lemma also covers a
blocked preflight for strict or indirect calls in this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalCellsComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects.Compound
open EvalCells (Store Memory Location Cell Scope Heap localId localFrame evalId top root context)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : Store} {caller strict direct : Bool} {x : String} {v : V}
  {loc : Location} {h : Heap} {chain : Scope} {r : Env.Record}
open EvalCells (FunctionBody)
variable {f : Option FunctionBody} {d : Destination}
open EvalCells (Body Change Closure ReturnState active sameHeap)
variable {b : Body} {p : EvalCells.Program} {c : Closure} {input out : ReturnState}


def emit : EvalTransfer.Compiler Body ReturnState := fun direct strict b =>
  use (gate true direct strict b.name b.decl.body) fun verdict =>
   require (verdict = .ready .caller) <|
    use (instantiate .caller b.name b.decl.body) fun _ =>
     use (readValue active localFrame b.name) fun initial =>
      use (publish "initial" initial) fun _ =>
       (finish b initial).bind fun result => .read fun state =>
         require (state.store.script.globals.own (key "initial") =
           some (.data initial true true false)) (.done (.normal result))

theorem emit_eq (direct strict : Bool) (b : Body) (input : ReturnState) :
    effect (emit direct strict b) input = EvalCells.evaluate direct strict b input := by
  rw [emit,use_eq,gate_eq,EvalCells.evaluate]
  have single {A B : Type} (a : A) (k : A → Option B) : (some a >>= k) = k a := rfl
  rw [single]
  rw [require_eq]
  apply continue_eq;intro _
  rw [use_unit,instantiate_eq]
  apply continue_eq;intro t
  rw [use_read]
  apply continue_eq;intro initial
  rw [use_unit,publish_eq]
  apply continue_eq;intro u
  rw [sequence,finish_eq]
  apply continue_eq;rintro ⟨result,finalState⟩
  dsimp only
  rw [effect,require_eq]
  apply continue_eq;intro _;rfl

theorem modeled : EvalTransfer.Models EvalCells.engine emit := emit_eq

theorem emit_iff {result} :
    Trace (emit true false b) ⟨s,none⟩ result out ↔
      ∃ t u initial v, result = .normal v ∧ EvalCells.Trace b s t u initial v out := by
  rw [Trace,trace_iff,emit_eq,EvalCells.evaluate_iff]

theorem retained (hit : Trace (emit true false b) ⟨s,none⟩ (.normal v) out) :
    ∃ t u initial, Trace (instantiate .caller b.name b.decl.body) s () t ∧
      Trace (readValue active localFrame b.name) t initial t ∧
      Trace (publish "initial" initial) t () u ∧
      Trace (finish b initial) ⟨u,none⟩ v out ∧
      out.store.script.globals.own (key "initial") = some (.data initial true true false) := by
  obtain ⟨t,u,a,val,e,steps⟩ := emit_iff.mp hit
  cases e
  exact ⟨t,u,a,store_trace.mpr ((instantiate_eq ..).trans steps.introduced),
    readValue_iff.mpr ⟨steps.first,rfl⟩,store_trace.mpr ((publish_eq ..).trans steps.saved),
    trace_iff.mpr ((finish_eq ..).trans steps.changed),steps.retained⟩

end JsProof.Test262.EvalCellsComposition
