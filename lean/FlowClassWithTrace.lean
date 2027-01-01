import FlowClassWithOperation

/-! Behavioral consequences at the VM boundary. No duplicate mask lookup
    occurs after resolution even if an accessor deletes the property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

variable {A : Type} {op : Eval A}

def Path (p : Built op) (s : World) (out : Signal A) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start p.code s)
    (Flow.VM.start (.done out) t)

variable {s t u r : World} {i : ObjectId} {x : String} {scope : Scope} {strict : Bool}

theorem selection {out} :
    Path (binding i x) s out t ↔ Selected s i x (out,t) :=
  (binding i x).trace.trans selected_iff

theorem fallthrough {out} (miss : Path (probeAt .resolve i x) s (.normal false) t) :
    Path (resolveAt x (i::scope)) s out u ↔ Path (resolveAt x scope) t out u := by
  rw [Path,Path,Built.trace,Built.trace,no_unscopables (Built.trace _ |>.mp miss)]

theorem recheck {out last}
    (first : Path (probeAt .resolve i x) s (.normal true) t)
    (mask : Path (maskAllows i x) t (.normal true) u)
    (second : Path (probeAt .read i x) u (.normal true) r) :
    Path (identifier (i::scope) strict x) s out last ↔ Path (access i (key x)) r out last := by
  rw [Path,Path,Built.trace,Built.trace,read_rechecks
    ((probeAt ..).trace.mp first) ((maskAllows ..).trace.mp mask) ((probeAt ..).trace.mp second)]

theorem deleted (scope : Scope)
    (first : Path (probeAt .resolve i x) s (.normal true) t)
    (mask : Path (maskAllows i x) t (.normal true) u)
    (gone : Path (probeAt .read i x) u (.normal false) r) :
    Path (identifier (i::scope) true x) s (.abrupt .bindingGone) r ∧
    Path (identifier (i::scope) false x) s (.normal .undef) r := by
  have chosen := selected_iff.mpr (.present ((probeAt ..).trace.mp first)
    ((maskAllows ..).trace.mp mask))
  have lost := disappeared_read ((probeAt ..).trace.mp gone)
  exact ⟨(identifier ..).trace.mpr ((selected_then_read chosen).trans lost.1),
    (identifier ..).trace.mpr ((selected_then_read chosen).trans lost.2)⟩

theorem same_reference {ref : Reference} {old step total : V} {status last}
    (picked : Path (resolveAt x scope) s (.normal ref) t)
    (got : Path (loadRef strict ref) t (.normal old) u)
    (plus : Path (sum old step) u (.normal total) r) :
    Path (executeOp scope strict (.update x step)) s status last ↔
      Path (storeRef strict ref total) r status last := by
  rw [Path,Path,Built.trace,Built.trace,update_keeps_reference
    ((resolveAt ..).trace.mp picked) ((loadRef ..).trace.mp got) ((sum ..).trace.mp plus)]

end JsProof.Test262.ProxyWith.ScopeFlow
