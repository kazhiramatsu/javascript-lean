import FlowResizeAttemptPair

/-! Array methods visit the current receiver through ordinary presence
and value operations and can stop before exhausting the initial range. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAttempts
open IteratorAttempt
open IteratorResizeCallback (Memory)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {q : Request} {env : IteratorAttempt.Assignments} {z w : Trail Source}
  {u v : Trail TypedRABAttempt.State} {a b other shrunk : Bool}
open TypedArrayFactoryComposition (required)
variable {p : IteratorAttempt.Program}

def arrayChecks (q : Request) (env : IteratorAttempt.Assignments) (z : Trail Source) :
    Code Unit Unit :=
  require (z.heap.extra.resized = true) <|
    require (columns env z.events 0 q.call.assertions.arguments = true) <|
      match z.result with
      | .normal value => require (matchesResult env z.heap q.before.nodes.length value
          q.call.assertions.result = true) (.done ())
      | _ => .blocked "abrupt Array attempt"

def array : Batch.Program (Request × IteratorAttempt.Assignments) Source Request where
  body := ordinary
  start c := c.1.before
  call c := Entry.invoke c.1 c.1.ops c.1.request 3
  check c := arrayChecks c.1 c.2

theorem array_iff : Batch.Accepted array (q,env) z ↔ IteratorAttempt.Verified q env z := by
  rw [Batch.Accepted,Flow.VM.execution_iff]
  change Runs (Entry.machine ordinary) (Entry.invoke q q.ops q.request 3) ⟨q.before,[]⟩
    z.result ⟨z.heap,z.events.reverse⟩ ∧ DataViewFlow.Trace (arrayChecks q env z) () () () ↔ _
  rw [Entry.invoke_iff (ordinary_ok q),arrayChecks,required,required,columns_iff]
  constructor
  · rintro ⟨⟨other,run,bound,value,same⟩,resized,recorded,checked⟩
    rw [List.append_nil] at same
    cases Typed.equal value same.symm
    refine ⟨run,bound,resized,recorded,?_⟩
    cases ret : z.result <;> rw [ret] at checked
    · exact ⟨_,rfl,matches_iff.mp (required.mp checked).1⟩
    · cases Flow.VM.execution_iff.mp checked
    · cases Flow.VM.execution_iff.mp checked
  · intro ok
    obtain ⟨value,ret,sat⟩ := ok.result
    refine ⟨⟨z,ok.steps,ok.bound,rfl,by rw [List.append_nil]⟩,ok.attempted,ok.arguments,?_⟩
    rw [ret]
    exact required.mpr ⟨matches_iff.mpr sat,.refl⟩

def ArrayRun (p : IteratorAttempt.Program) (a b : Bool) (env : IteratorAttempt.Assignments)
    (z w : Trail Source) := Pair array (p.first a) (p.second a b) env z w

theorem array_run : ArrayRun p a b env z w ↔ IteratorAttempt.Success p a b env z w := by
  rw [ArrayRun,pair_iff,array_iff,array_iff]
  exact ⟨fun ⟨sel,one,kept,two⟩ => ⟨sel,one,kept,two⟩,
    fun old => ⟨old.selected,old.shrink,old.inherited,old.grow⟩⟩

end JsProof.Test262.ResizeAttempts
