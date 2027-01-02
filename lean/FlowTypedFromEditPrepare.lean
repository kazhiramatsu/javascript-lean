import FlowTypedFromEditMap

/-! The source may be a literal array, a separately constructed view,
or the destination itself. In the last case the initial copy calls set
before the iterator starts consuming the source. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEditComposition
open TypedFromEdit
open TypedStaticEdit (Image)
open Objects.TypedArrays.Static (Phase End)
open Flow.Linear (Code machine expansion effect sequence fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedStaticGate.Id (ctor src typed fromFn)
variable {h t : Memory} {p : TypedFromEdit.Program} {q : Config} {le : Bool}
open TypedSequencePlans (Eventually run finish run_iff)
open TypedIntrinsic (Read trace_iff)
open Objects (Calls)
open Objects.TypedArrays
variable {a b : Image} {z : End State}

def Called (q : Config) (le : Bool) (h : Memory) (z : End State) :=
  Eventually fun n => Trace (run (fire q le) (port q le) q.context (ops q le) h n) ()
    (finish z) ()

theorem called_iff : Called q le h z ↔ Static.Runs q.context (ops q le) h .start z :=
  run_iff (dispatches q le) (models q le)

inductive Ready (p : TypedFromEdit.Program) (le : Bool) : Image → Image → Prop
  | plain : p.src = .array → Ready p le p.zero p.empty
  | built {z : End State} : p.src = .typed →
      Called p.build le (initial p.build p.empty p.empty) z →
      z.phase = .result → z.status = .normal (.object p.build.target) → z.heap.extra.bad = false →
      Ready p le p.zero z.heap.extra.dest
  | copied {z : Transfer.End State} : p.src = .same →
      (∀ fn : Calls State, Read fn (initial p.config p.zero p.empty) src (key "set")
        (initial p.config p.zero p.empty).nodes.length
        (.normal (.object setFn)) (initial p.config p.zero p.empty)) →
      Flow.TypedTransfer.Execution (initPort p le) (context p) (setup p le)
        (initial p.config p.zero p.empty) .start z →
      z.phase = .result → z.status = .normal → z.heap.extra.bad = false →
      Ready p le z.heap.extra.dest p.empty

theorem ready_iff : Ready p le a b ↔ Prepared p le a b := by
  constructor
  · intro h
    cases h with
    | plain x => exact .plain x
    | built x r y z w => exact .built x (called_iff.mp r) y z w
    | copied x m r y z w =>
      exact .copied x (fun fn => trace_iff.mp (m fn))
        ((Flow.TypedTransfer.execution_iff (init_models p le)).mp r) y z w
  · intro h
    cases h with
    | plain x => exact .plain x
    | built x r y z w => exact .built x (called_iff.mpr r) y z w
    | copied x m r y z w =>
      exact .copied x (fun fn => trace_iff.mpr (m fn))
        ((Flow.TypedTransfer.execution_iff (init_models p le)).mpr r) y z w

end JsProof.Test262.TypedFromEditComposition
