import FlowClassProbeFile

/-! The poison accessor and failed strict deletion leave the same
    activation intact. The setter probe allocates its right-hand side first. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentProbes.ProbeFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit effect_of_implements isolate)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Code)

theorem poison_read (vs : List V) :
    Runs machine (operation true (.read .callee)) (activation true vs)
      .typeError (activation true vs) := by
  rw [Flow.Linear.runs_iff,operation_effect]
  exact (strict_access_fails vs).1

theorem poison_delete (vs : List V) :
    Runs machine (operation true (.erase .callee)) (activation true vs)
      .typeError (activation true vs) := by
  rw [Flow.Linear.runs_iff,operation_effect]
  exact (strict_access_fails vs).2

theorem poison_set (vs : List V) :
    let h := activation true vs
    Runs machine (tryWrite true (.object arg) .callee) h true (h.allocate normalObject).2 := by
  intro h
  have valid : receiver h (.object arg) = some arg := by
    have lt : arg < h.nodes.length := Heap.node_lt (activation_node true vs)
    change (do guard (arg < h.nodes.length); return arg) = _
    unfold guard; rw [ite_eq_left lt]; rfl
  rw [Flow.Linear.runs_iff,tryWrite,effect,valid]
  change effect ((emit fun s : Store => s.allocate normalObject).bind _) _ = _
  rw [sequence,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  have fail : put true (h.allocate normalObject).2 arg .callee
      (.object (h.allocate normalObject).1) = some (.typeError,(h.allocate normalObject).2) :=
    callee_after_allocation vs normalObject
  rw [sequence,set_effect,fail]
  rfl

theorem sloppy (vs : List V) :
    Runs machine (operation false (.read .callee)) (activation false vs)
      (.normal (.object fn)) (activation false vs) ∧
    Runs machine (operation false (.erase .callee)) (activation false vs)
      (.normal (boolean true))
      ((activation false vs).setNode arg ((localObject false vs).erase ArgumentScripts.calleeKey)) := by
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff,operation_effect,operation_effect]
  exact sloppy_access vs

end JsProof.Test262.ArgumentProbes.ProbeFlow
