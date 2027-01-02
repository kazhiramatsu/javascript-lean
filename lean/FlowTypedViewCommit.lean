import FlowTypedViewApply

/-! Commit the projected write to the actual shared block, carrying
the input maximum unchanged. The predecessor and current maximum
are not recoverable merely by comparing element reads. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewComposition
open TypedViewPlan
open IteratorResize (Region Site Buffer)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {l : Layout} {b c : Block} {s : Buffer}
  {x : Slot} {r : Region} {i v n : Nat}
open Flow.Linear (isolate isolate_iff)
open Objects.Assign (indexKey)
open TypedViewDefine (data)
open TypedViewWrite (layout store)
open TypedArrayWrite (orThrow)
open TypedWriteComposition (define)
variable {success : Bool}

def blank : Objects.Heap Unit := ⟨[],()⟩

def commit (x : Slot) (r : Region) (e : Element) (le : Bool) (i v : Nat) :
    Code Block (Objects.Completion Objects.Value) :=
  .read fun b =>
    let applyValue := define (fun _ _ => none) (layout x r e le) (indexKey i) (data e v)
    (isolate (store b blank) applyValue).bind fun pair =>
      match pair.2.capacity with
      | .detached => .blocked "detached backing after direct scalar write"
      | .live n => .write ⟨n,b.maximum,pair.2.bytes⟩ (.done (orThrow x.index pair.1))

def response (x : Slot) (success : Bool) : Objects.Completion Objects.Value :=
  if success then .normal (.object x.index) else .typeError

theorem committed (step : Changed x r e le b i v success c) :
    Trace (commit x r e le i v) b (response x success) (preserve b c) := by
  rw [Trace,Flow.VM.execution_iff,commit,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  have act := step.2.2.1 Unit (fun _ _ => none) blank
  exact ⟨(.normal success,store c blank),b,
    isolate_iff.mpr ⟨Flow.VM.execution_iff.mp act,rfl⟩,
    .write (Flow.Runs.done_iff.mpr ⟨step.2.2.2,rfl⟩)⟩

theorem commit_iff {answer : Objects.Completion Objects.Value} {u : Block}
    (step : Changed x r e le b i v success c) :
    Trace (commit x r e le i v) b answer u ↔ response x success = answer ∧ preserve b c = u := by
  have ran := Flow.Linear.trace_iff.mp (committed step)
  rw [Trace,Flow.Linear.trace_iff,ran,Option.some.injEq,Prod.mk.injEq]

theorem preserved_maximum {answer : Objects.Completion Objects.Value} {u : Block}
    (run : Trace (commit x r e le i v) b answer u) : u.maximum = b.maximum := by
  rw [Trace,Flow.VM.execution_iff,commit,Flow.Runs.read_iff,Flow.Runs.bind_iff] at run
  obtain ⟨⟨_,st⟩,_,_,last⟩ := run
  dsimp only at last
  cases active : st.capacity with
  | detached => rw [active] at last; cases last
  | live =>
    rw [active] at last
    cases Flow.Runs.write_iff.mp last
    rfl

end JsProof.Test262.TypedViewComposition
