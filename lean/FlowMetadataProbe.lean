import FlowMetadataInspect
import FlowComponent

/-!
Replay propertyHelper one ordinary operation at a time. The heap is the
only mutable component. The caller keeps the enclosing script's names,
symbol registry, plain-object identities and event history.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionMetadataComposition
open Values Objects FunctionMetadata
open Classes (Memory)
open Classes.WithProperties (trip trial trip_probe)

abbrev ProbeCode := Flow.Plan Store Empty Unit
abbrev isolated : Flow.System Store Empty Unit := Flow.plain Empty.elim

def fetchValue (call : Calls Memory) (i : ObjectId) (k : Key) :
    ProbeCode (Objects.Completion JSVal) :=
  .action (fun h => Objects.get call h i k (.object i) 1) "missing data property"

def replaceValue (call : Calls Memory) (i : ObjectId) (k : Key) (v : JSVal) :
    ProbeCode (Objects.Completion Bool) :=
  .action (fun h => Objects.set call h i k v (.object i) 1) "cannot attempt property write"

def remove (i : ObjectId) (k : Key) : ProbeCode (Objects.Completion Bool) :=
  .action (fun h => Properties.delete h i k) "cannot attempt delete"

def restore (call : Calls Memory) (i : ObjectId) (k : Key) (old : JSVal) (w : Bool) :
    ProbeCode Unit :=
  if w then
    (replaceValue call i k old).bind fun result =>
      if result = .normal true then .done () else .blocked "restore failed"
  else .done ()

def probe (call : Calls Memory) (i : ObjectId) (k : Key) (test : JSVal) (w : Bool) :
    ProbeCode JSVal :=
  (fetchValue call i k).bind fun
    | .normal old =>
      (replaceValue call i k test).bind fun status =>
        if status = .normal w then
          (fetchValue call i k).bind fun
            | .normal observed =>
              if Properties.same observed test = w then
                (restore call i k old w).bind fun _ =>
                  (remove i k).bind fun deleted =>
                    if deleted = .normal true then .done old else .blocked "delete failed"
              else .blocked "unexpected readback"
            | _ => .blocked "readback failed"
        else .blocked "unexpected writability"
    | _ => .blocked "initial read failed"

variable {call : Calls Memory} {i : ObjectId} {k : Key} {h ready after : Store}
  {old test : JSVal} {w : Bool}

theorem run_probe
    (get : Get call h i k (.object i) 1 (.normal old,h))
    (write : Properties.WriteProbe call h i k old test w ready)
    (delete : Properties.delete ready i k = some (.normal true,after)) :
    Flow.Runs isolated (probe call i k test w) h old after := by
  obtain ⟨changed,observed,first,second,same,back⟩ := write
  have restored : Flow.Runs isolated (restore call i k old w) changed () ready := by
    rcases back with ⟨rfl,ran⟩ | ⟨rfl,rfl⟩
    · rw [restore,ite_eq_left rfl]
      apply Flow.Runs.bind (Flow.Runs.action_iff.mpr (set_iff.mp ran))
      rw [ite_eq_left rfl]
      exact .done
    · exact .done
  rw [probe]
  apply Flow.Runs.bind (Flow.Runs.action_iff.mpr (get_iff.mp get))
  apply Flow.Runs.bind (Flow.Runs.action_iff.mpr (set_iff.mp first))
  rw [ite_eq_left rfl]
  apply Flow.Runs.bind (Flow.Runs.action_iff.mpr (get_iff.mp second))
  dsimp only
  rw [ite_eq_left same]
  apply Flow.Runs.bind restored
  apply Flow.Runs.bind (Flow.Runs.action_iff.mpr delete)
  rw [ite_eq_left rfl]
  exact .done

theorem probe_iff {v : JSVal} {t : Store}
    (get : Get call h i k (.object i) 1 (.normal old,h))
    (write : Properties.WriteProbe call h i k old test w ready)
    (delete : Properties.delete ready i k = some (.normal true,after)) :
    Flow.Runs isolated (probe call i k test w) h v t ↔
      some (old,after) = some (v,t) := by
  have ran := run_probe get write delete
  rw [Option.some.injEq,Prod.mk.injEq]
  exact ⟨ran.deterministic,fun ⟨rfl,rfl⟩ => ran⟩

end JsProof.Test262.FunctionMetadataComposition
