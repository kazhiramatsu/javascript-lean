import FlowClassTrapFrameRead
import FlowClassDescriptorDefine
import FlowClassLinearFallback

/-! ToPropertyDescriptor is decomposed into the six ordered field
    operations. This profile has inert accessors and excludes accessor results. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

open Flow.Linear (effect_of_implements)
open Objects.Properties (Fields)

def inertCall : Flow.OrdinaryAccess.Dispatcher Unit Empty Empty :=
  fun _ _ _ => .done .typeError

theorem inert_calls : Flow.OrdinaryAccess.Dispatches machine inertCall inert.call :=
  fun _ _ _ => Flow.Effect.Implements.done _

def fields (i : ObjectId) : Code Fields :=
  .read fun s => fetch (s.ordinary i) fun o =>
  insist (o.prototype.isNone || o.prototype == some 0) <|
  (isolate s.heap (Flow.DescriptorEffect.descriptor inert inertCall 3 (.object i))).bind fun
  | (.normal d,_) => insist (!d.accessor) (.done d)
  | _ => .blocked "descriptor conversion failed"

theorem fields_read (i s) : Reads s (fields i) (readFields s i) := by
  change Reads s _ _
  unfold Reads
  rw [fields,effect,readFields]
  apply Reads.fetch
  intro o
  apply Reads.insist
  apply Reads.bind (show Reads s _ _ from
    (Flow.Linear.isolate_eq ..).trans
      (congrArg (Option.map fun r => (r,s))
        (effect_of_implements (Flow.DescriptorEffect.descriptor_iff inert_calls ..) _)))
  rintro ⟨out,_⟩
  cases out with
  | normal d => apply Reads.insist; rfl
  | _ => rfl

def direct (x : String) : Code Unit :=
  .read fun s => fetch (s.idOf x) fun i => insist (i == s.proxy) (.done ())

theorem direct_read (x s) : Reads s (direct x) (s.direct x) := by
  unfold Reads
  rw [direct,effect,StoreState.direct]
  apply Reads.fetch
  intro i
  cases i == s.proxy <;> rfl

def receiver (x : String) (k : Key) : Code ObjectId :=
  .read fun s => fetch (s.idOf x) fun i => insist (reaches s i k) (.done i)

theorem receiver_read (x k s) : Reads s (receiver x k) (s.receiver x k) := by
  unfold Reads
  rw [receiver,effect,StoreState.receiver]
  apply Reads.fetch
  intro i
  apply Reads.insist
  rfl

end JsProof.Test262.ProxyCall.TrapFlow
