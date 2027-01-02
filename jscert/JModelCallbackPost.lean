import JModelCallbackEvent

/-!
An observer receives exactly the events of the current invocation.
It can read or mutate the returned heap while keeping those events,
including any earlier history, in the machine log. An outer execution
can therefore distinguish the method's heap from the checked heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.CallbackSegment
open Flow Flow.Callback Objects.ArrayCallback
variable {S A : Type} {ops : Ops S} {h z : Objects.Heap S} {r : Objects.ArrayCallback.Request}
  {out : Trail S} {cap : Nat} {log : List Event} {t : Profile.State S}

def collect (n : Nat) (c : Objects.Completion Objects.Value) (s : Profile.State S) : Trail S :=
  ⟨c,s.heap,(s.log.take (s.log.length - n)).reverse⟩

theorem collect_after (tr : Trail S) (log : List Event) :
    collect log.length tr.result (after tr log) = tr := by
  unfold collect after
  dsimp only
  rw [List.length_append,Nat.add_sub_cancel,List.take_left,List.reverse_reverse]

def capture (ops : Ops S) (r : Objects.ArrayCallback.Request) (cap : Nat) :
    Profile.Code S (Trail S) :=
  .read fun s =>
    (Profile.bounded ops r cap).bind fun c => .read fun t => .done (collect s.log.length c t)

theorem capture_iff :
    Runs (Profile.machine ops) (capture ops r cap) ⟨h,log⟩ out t ↔
      Bounded ops h r cap out ∧ t = after out log := by
  rw [capture,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨c,u,exec,observed⟩
    obtain ⟨tr,hit,rfl,rfl⟩ := Profile.bounded_iff.mp exec
    have seen : collect log.length tr.result (after tr log) = out ∧ after tr log = t :=
      Runs.done_iff.mp (Runs.read_iff.mp observed)
    rw [collect_after] at seen
    obtain ⟨rfl,eq⟩ := seen
    exact ⟨run_iff.mpr hit,eq.symm⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,_,VM.execution_iff.mp (ok log),.read (Runs.done_iff.mpr ⟨collect_after _ _,rfl⟩)⟩

theorem next_iff {next : Trail S → Profile.Code S A} {result : A} :
    VM.Trace (Profile.machine ops).expand (VM.start ((capture ops r cap).bind next) ⟨h,log⟩)
      (VM.start (.done result) t) ↔
    ∃ tr, Bounded ops h r cap tr ∧ VM.Trace (Profile.machine ops).expand
      (VM.start (next tr) (after tr log)) (VM.start (.done result) t) := by
  rw [VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨tr,u,head,tail⟩
    obtain ⟨seen,rfl⟩ := capture_iff.mp head
    exact ⟨tr,seen,VM.execution_iff.mpr tail⟩
  · rintro ⟨tr,seen,tail⟩
    exact ⟨tr,_,capture_iff.mpr ⟨seen,rfl⟩,VM.execution_iff.mp tail⟩

def finish (observe : Trail S → Option (Objects.Heap S)) (out : Trail S) :
    Profile.Code S (Trail S) :=
  .action (fun s => (observe out).map fun z => (out,{s with heap := z}))
    "unsupported post-call observation"

def Followed (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArrayCallback.Request) (cap : Nat)
    (observe : Trail S → Option (Objects.Heap S)) (out : Trail S) (z : Objects.Heap S) :=
  ∀ log, VM.Trace (Profile.machine ops).expand
    (VM.start ((capture ops r cap).bind (finish observe)) ⟨h,log⟩)
    (VM.start (.done out) ⟨z,out.events.reverse ++ log⟩)

variable {observe : Trail S → Option (Objects.Heap S)}

theorem follow_iff : Followed ops h r cap observe out z ↔
    Bounded ops h r cap out ∧ observe out = some z := by
  constructor
  · intro ok
    obtain ⟨tr,seen,rest⟩ := next_iff.mp (ok [])
    rw [VM.execution_iff,finish,Runs.action_iff] at rest
    obtain ⟨u,hit,same⟩ := Objects.Assign.map_some rest
    change ((tr,⟨u,tr.events.reverse ++ []⟩) : Trail S × Profile.State S) =
      (out,⟨z,out.events.reverse ++ []⟩) at same
    cases same
    exact ⟨seen,hit⟩
  · rintro ⟨seen,hit⟩ log
    refine next_iff.mpr ⟨out,seen,VM.execution_iff.mpr (Runs.action_iff.mpr ?_)⟩
    rw [hit]
    rfl

theorem Followed.unique {tr : Trail S} {u : Objects.Heap S}
    (left : Followed ops h r cap observe out z) (right : Followed ops h r cap observe tr u) :
    out = tr ∧ z = u := by
  obtain ⟨a,b⟩ := follow_iff.mp left
  obtain ⟨c,d⟩ := follow_iff.mp right
  cases a.whole.unique c.whole
  exact ⟨rfl,Option.some.inj (b.symm.trans d)⟩

end JsProof.JSCert.Registered.CallbackSegment
