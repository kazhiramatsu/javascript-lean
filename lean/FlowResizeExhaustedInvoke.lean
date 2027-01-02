import FlowResizeExhaustedReply

/-! Keep the cursor and reflected heap together through a complete
next request. The expected done flag is checked before the value. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeExhausted
open TypedRABExhausted (iteratorId Command Pair)
open IteratorResize (layout)
open IteratorIndexed (Level base)
open Objects.Iteration
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABExhausted.Program} {le done : Bool} {b t : Block}
  {w z : Level} {i j n : Nat} {v : Values.Datum} {q : Pair} {xs ys : List Command}
open StringScripts (getter)
open Objects.IteratorResult (doneKey valueKey)
open Flow.IndexedLoop (storage)

def expect (i : Nat) (key : Objects.Key) (v : Objects.Value) : Code Level Unit :=
  .read fun w =>
    (storage.embed (TypedIntrinsic.read getter i key w.heap.nodes.length)).bind fun out =>
      require (out = .normal v) (.done ())

theorem expect_run {k : Objects.Key} {v : Objects.Value}
    (got : TypedIntrinsic.Read getter w.heap i k w.heap.nodes.length (.normal v) w.heap) :
    Runs machine (expect i k v) w () w :=
  Runs.read_iff.mpr (Runs.bind_iff.mpr ⟨.normal v,w,
    storage.frame.mpr ⟨w.heap,Flow.VM.execution_iff.mp got,rfl⟩,
    require_iff.mpr ⟨rfl,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩⟩)

def next (p : TypedRABExhausted.Program) (le : Bool) (b : Block)
    (done : Bool) (v : Values.Datum) : Code Level Unit :=
  (expect iteratorId IteratorObjects.nextKey (.object base.nextId)).bind fun _ =>
    (invoke p le b).bind fun
      | .normal i =>
        (expect i doneKey (.primitive (.flag done))).bind fun _ =>
          (expect i valueKey (.primitive v)).bind fun _ =>
            .read fun z => require (z.cursor.source.isNone = done) (.done ())
      | _ => .blocked "expected an iterator result"

theorem next_run (reply : Reply p le b w done v i z) :
    Runs machine (next p le b done v) w () z := by
  refine Runs.bind_iff.mpr ⟨(),w,expect_run reply.method,?_⟩
  refine Runs.bind_iff.mpr ⟨.normal i,z,Flow.VM.execution_iff.mp reply.advance,?_⟩
  refine Runs.bind_iff.mpr ⟨(),z,expect_run reply.status,?_⟩
  exact Runs.bind_iff.mpr ⟨(),z,expect_run reply.result,
    Runs.read_iff.mpr (require_iff.mpr ⟨reply.finished,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩)⟩

theorem extra_excluded (closed : w.cursor.source = none) (pad : Objects.Object) :
    ∃ i t, Objects.IteratorResult.Created w.heap layout.object .undef true i t ∧
      ∀ u : Level, t = u.heap → ¬ Trace (invoke p le b) w (.normal i) u := by
  obtain ⟨t,old,_,no⟩ := Flow.ResultAllocation.extra_heap w.heap layout.object .undef true pad
  refine ⟨_,t,old,?_⟩
  intro u eq ran
  apply no
  apply Flow.ResultAllocation.exact_iff.mpr
  rw [eq]
  exact congrArg (fun a : Indexed.Answer StringScripts.State => (a.1,a.2.heap))
    ((finished closed).mp ran)

end JsProof.Test262.ResizeExhausted
