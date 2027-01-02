import JModelResourceCall

/-!
Effects visible after the direct built-ins. Moving separates identities
and transfers pending entries. Repeated synchronous disposal is inert.
The immediate asynchronous branch returns a fresh settled promise.
A nonempty list cannot silently pass through the no-callback path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Disposable
open Objects Test262 Test262.ResourceStack
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch require require_eq sequence lookup action)
variable {k : Family} {m t u : Machine} {i : ObjectId} {x : String} {op : Method}

theorem transfer {entries : List Resources.Entry} {o : Object}
    (node : m.heap.node i = some o)
    (hit : m.heap.extra.stacks i = some (k,.pending entries)) :
    ∃ j t, Runs machine (dispatch k i .move none) m (.ok (.object j)) t ∧
      j ≠ i ∧ m.heap.node j = none ∧ t.heap.node j = some {prototype := some 4} ∧
      t.heap.node i = some o ∧ t.heap.extra.stacks i = some (k,.disposed) ∧
      t.heap.extra.stacks j = some (k,.pending entries) ∧
      t.heap.extra.store = m.heap.extra.store ∧ t.nextSymbol = m.nextSymbol := by
  obtain ⟨j,h,step,ne,absent,fresh,original,closed,moved,saved⟩ := Resources.moved node hit 4
  refine ⟨j,{m with heap := h},?_,ne.symm,absent,fresh,original,closed,moved,saved,rfl⟩
  rw [Flow.Linear.runs_iff,dispatch_eq,perform,step]
  rfl

theorem inert (hit : m.heap.extra.stacks i = some (.sync,.disposed)) :
    Runs machine (dispatch .sync i .dispose none) m (.ok .undef) m := by
  rw [Flow.Linear.runs_iff,dispatch_eq,perform]
  simp only [Resources.repeat_dispose hit]
  rfl

theorem no_skip {e : Resources.Entry} {es : List Resources.Entry}
    (hit : m.heap.extra.stacks i = some (.sync,.pending (e :: es))) (answer : Outcome) :
    ¬ Runs machine (dispatch .sync i .dispose none) m answer t := by
  rw [Flow.Linear.runs_iff,dispatch_eq,perform]
  simp only [Resources.sync_started hit,Resources.drain]
  cases Resources.syncCall e <;> intro ok <;> cases ok

theorem settled {phase : Resources.Phase}
    (hit : m.heap.extra.stacks i = some (.async,phase))
    (empty : phase = .pending [] ∨ phase = .disposed) :
    ∃ j t, Runs machine (dispatch .async i .dispose none) m (.ok (.object j)) t ∧
      m.heap.node j = none ∧ t.heap.node j = some {prototype := some 11} ∧
      ResourcePromise.receipt j t.heap = some (.settled ResourcePromise.success) ∧
      t.heap.extra.stacks i = some (.async,.disposed) ∧
      t.heap.extra.store.jobs.queue = m.heap.extra.store.jobs.queue ∧
      t.heap.extra.store.jobs.unhandled = m.heap.extra.store.jobs.unhandled ∧
      t.nextSymbol = m.nextSymbol := by
  obtain ⟨j,h,step,free,node,receipt,slot,jobs,unhandled⟩ :=
    ResourcePromise.no_wait hit empty 11 12
  refine ⟨j,{m with heap := h},?_,free,node,receipt,slot,jobs,unhandled,rfl⟩
  rw [Flow.Linear.runs_iff,dispatch_eq,perform]
  simp only [step]
  rfl

theorem separate_promises {phase : Resources.Phase}
    (hit : m.heap.extra.stacks i = some (.async,phase))
    (empty : phase = .pending [] ∨ phase = .disposed) :
    ∃ j t l u, Runs machine (dispatch .async i .dispose none) m (.ok (.object j)) t ∧
      Runs machine (dispatch .async i .dispose none) t (.ok (.object l)) u ∧
      j ≠ l ∧ u.heap.extra.store.jobs.queue = m.heap.extra.store.jobs.queue := by
  obtain ⟨j,t,step,_,live,_,closed,queue,_⟩ := settled hit empty
  obtain ⟨l,u,next,absent,_,_,_,more,_⟩ := settled closed (.inr rfl)
  refine ⟨j,t,l,u,step,next,?_,more.trans queue⟩
  intro eq
  cases eq
  cases live.symm.trans absent

end JsProof.JSCert.Registered.Disposable
