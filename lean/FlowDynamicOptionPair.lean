import FlowAsyncTasks
import FlowModuleLocals
import Test262DynamicOptionPair

/-!
Two imports may publish in either order, with or without interleaved
element jobs. The FIFO order determines the reaction, while each slot is
selected by its source index. There is a single shared namespace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace JsProof.Test262.DynamicOptionComposition.Load
open DynamicOption.Load
open Flow.Linear (Code effect fetch insist machine expansion)
open ModuleDynamic (returned)
open ModuleImportSpace (namespaceValue result)

open DynamicOption.Load.Pair (Engine Partial Report Reaction)
open ModuleLocals (commit)

def pool : Flow.Linear.Projection Engine Partial :=
  Flow.Linear.projection Partial.engine (fun s e => {s with engine := e})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def command (op : AsyncEdge.Op Reaction) : Code Partial Unit :=
  pool.lift id (AsyncTaskComposition.apply op)

def beginPair := Flow.Series.compile command
  [.alloc,.alloc,.alloc,.alloc,.on 0 (.collect false),
   .alloc,.on 1 (.collect true),.alloc,.on 2 .consume,.alloc,.on 5 .notify]

def publish (i : Nat) := command (.settle i namespaceValue)

def pair (reverse together : Bool) : Code Partial Unit :=
  let next := commit Pair.collect
  let first := publish (if reverse then 1 else 0)
  let last := publish (if reverse then 0 else 1)
  beginPair.bind fun _ => first.bind fun _ =>
    (if together then last.bind fun _ => next else next.bind fun _ => last).bind fun _ => next

def take (notify : Bool) : Code Partial Async.Outcome :=
  .read fun p =>
    let next (r : Async.Outcome) := Flow.Plan.write
      {p with engine := {p.engine with queue := []}} (.done r)
    match notify,p.engine.queue with
    | false,[(.consume,r)] => next r
    | true,[(.notify,r)] => next r
    | _,_ => .blocked "unexpected pair reaction"

def report (passed : Bool) : Code Partial (List Async.Outcome) :=
  (take false).bind fun value =>
    insist (decide (value = Pair.arrayValue)) <|
      (command (.settle 5 (result passed))).bind fun _ =>
        (take true).bind fun answer =>
          (command (.settle 6 returned)).bind fun _ => .done [answer]

def initial : Partial := {engine := {}}

theorem begin_eq :
    effect beginPair initial = Pair.begin.map (fun e => ((),{engine := e})) := rfl

theorem pair_eq (reverse together : Bool) :
    effect (pair reverse together) initial = (Pair.ready reverse together).map (Prod.mk ()) := by
  cases reverse <;> cases together <;> rfl

def Collected (reverse together passed : Bool) (p : Partial) (r : Report) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (pair reverse together) initial)
      (Flow.VM.start (.done ()) p) ∧
  Flow.VM.Trace expansion (Flow.VM.start (report passed) p)
      (Flow.VM.start (.done r.notices) {p with engine := r.state})

theorem collected_iff {reverse together passed : Bool} {p : Partial} {r : Report} :
    Collected reverse together passed p r ↔
      Pair.ready reverse together = some p ∧ Pair.after p passed = some r := by
  rw [Collected,Flow.Linear.trace_iff,Flow.Linear.trace_iff]
  have ready : effect (pair reverse together) initial = some ((),p) ↔
      Pair.ready reverse together = some p :=
    Flow.Linear.runs_iff.symm.trans (ModuleLocals.exact_step (pair_eq reverse together))
  have endStep (h : Pair.ready reverse together = some p) :
      effect (report passed) p =
        (Pair.after p passed).map (fun v => (v.notices,{p with engine := v.state})) := by
    cases reverse <;> cases together <;> cases h <;> cases passed <;> rfl
  constructor
  · rintro ⟨run,finished⟩
    have eq := ready.mp run
    rw [endStep eq] at finished
    obtain ⟨⟨seen,s⟩,after,same⟩ := Objects.Assign.map_some finished
    obtain ⟨notices,state⟩ := r
    cases same
    exact ⟨eq,after⟩
  · rintro ⟨run,finished⟩
    exact ⟨ready.mpr run,by rw [endStep run,finished]; rfl⟩

end JsProof.Test262.DynamicOptionComposition.Load
