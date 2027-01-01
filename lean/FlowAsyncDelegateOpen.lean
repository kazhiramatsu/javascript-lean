import FlowAsyncDelegateAcquire

/-! Construct and enter the selected generator, issue the initial
    commands and install the observers. Neither the eventual outcome
    of a queued request nor the result of a then job is needed here. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

variable {p : AsyncDelegate.Program} {o : Origin} {proc : Process} {m : Motion} {tag : Tag}

def empty : Machine := ⟨none,{}⟩

def invokeGenerator (p : AsyncDelegate.Program) : Code Origin :=
  (pureStep (select p.form)).bind fun selected =>
    (pureStep (enter ⟨selected,0,.suspendedStart⟩)).bind fun active =>
      (begin p.setup).bind fun mode =>
        .read fun state => .done ⟨active,mode,state.heap⟩

theorem invoke_iff :
    Flow.Runs sys (invokeGenerator p) ⟨initial p.setup,s,xs⟩ o w ↔
      activate p = some o ∧ w = ⟨o.sync,s,xs⟩ := by
  rw [invokeGenerator,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨selection,_,chosen,rest⟩
    obtain ⟨first,rfl⟩ := pure_iff.mp chosen
    obtain ⟨active,_,entered,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨second,rfl⟩ := pure_iff.mp entered
    obtain ⟨mode,_,setup,last⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨heap,run,rfl⟩ := (started _).mp setup
    rw [Flow.Runs.read_iff,Flow.Runs.done_iff] at last
    obtain ⟨rfl,rfl⟩ := last
    rw [activate,first]
    dsimp only [Bind.bind,Option.bind]
    rw [second]
    dsimp only [Bind.bind,Option.bind]
    rw [run]
    exact ⟨rfl,rfl⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨known,setup,_⟩ := activation ok
    refine ⟨_,_,pure_iff.mpr ⟨selected _,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨o.running,_,pure_iff.mpr ⟨?_,rfl⟩,Flow.Runs.bind_iff.mpr
        ⟨_,_,(started _).mpr ⟨_,setup,rfl⟩,.read .done⟩⟩⟩
    rw [known]
    rfl

def startup : Motion → Option Nat × Nat × List Command
  | .immediate e => (none,1,[.alloc,.settle 0 (Answer.failed e).outcome])
  | .queued r => (none,2,[.alloc,.alloc,.settle 1 r.outcome,.on 1 .resume])
  | .deferred fn => (some fn,2,[.alloc,.alloc,.on 1 .resume])

def opening (m : Motion) (tag : Tag) : Code Machine :=
  let (host,k,commands) := startup m
  .read fun state =>
    .write ⟨state.heap,⟨host,state.machine.tasks⟩,state.pending⟩
      ((issue (commands ++ register k tag)).bind fun _ =>
        .read fun next => .done next.machine)

def opened (m : Motion) (tag : Tag) : Option Machine := do
  let (host,k,commands) := startup m
  let tasks ← AsyncEdge.issue {} (commands ++ register k tag)
  return ⟨host,tasks⟩

theorem opening_iff :
    Flow.Runs sys (opening m tag) ⟨h,empty,xs⟩ s w ↔
      opened m tag = some s ∧ w = ⟨h,s,xs⟩ := by
  unfold opening opened
  obtain ⟨host,k,commands⟩ := startup m
  rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,run,last⟩
    obtain ⟨tasks,result,rfl⟩ := issue_iff.mp run
    rw [Flow.Runs.read_iff,Flow.Runs.done_iff] at last
    obtain ⟨rfl,rfl⟩ := last
    dsimp only [empty] at result
    dsimp only
    rw [result]
    exact ⟨rfl,rfl⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨_,steps,done⟩ := AsyncEdge.bind_some ok
    cases done
    exact ⟨(),_,issue_iff.mpr ⟨_,steps,rfl⟩,.read .done⟩

theorem opening_agrees (a : Advanced p.setup o proc) :
    opened o.mode p.observer.tail = proc.opening p := by
  cases a with
  | immediate mode | awaiting mode _ | deferred mode _ _ => rw [mode]; rfl

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.invoke_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.opening_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.opening_agrees
