import FlowAsyncPromisePrototypeIndex

/-!
Observers subscribe before any queued element or assimilation job is
executed. The heap retained at launch includes every accessor effect,
including an abrupt read and subsequent deletion of the hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromisePrototypeComposition
open AsyncPromisePrototype
open PromiseMethod (World Job)
open AsyncPromiseOrder (State Group)
open Flow.Linear (Code effect store machine expansion fetch insist isolate)


def chain (f : File) (id : Nat) (w : World) : Code Heap (Nat × World) :=
  isolate w (PromiseMethodComposition.chain id f.links)

theorem chain_eq (f : File) (id : Nat) (w : World) (h : Heap) :
    effect (chain f id w) h = (PromiseMethod.chain w id f.links).map fun p => (p,h) := by
  rw [chain,Flow.Linear.isolate_eq,
    PromiseNative.returned (PromiseMethodComposition.chain_exact ..)]

def subscribe (f : File) (o : Opened) : Code Heap Ready :=
  (chain f o.group.cap.dest o.world).bind fun p =>
    .read fun h => .done ⟨h,o.group,o.world,p.2,p.2,p.1⟩

theorem subscribe_eq (f : File) (o : Opened) :
    effect (subscribe f o) o.heap =
      (AsyncPromisePrototype.subscribe f o).map fun r => (r,r.heap) := by
  rw [subscribe,Flow.Linear.sequence,chain_eq,AsyncPromisePrototype.subscribe]
  cases PromiseMethod.chain o.world o.group.cap.dest f.links <;> rfl

def prime (f : File) (o : Starting) : Code Heap Ready :=
  (chain f o.group.cap.dest o.state.world).bind fun p =>
    (receive f.kind (o.state.replace p.2)).bind fun after =>
      .read fun h => .done ⟨h,o.group,o.state.world,p.2,after.world,p.1⟩

theorem prime_eq (f : File) (o : Starting) :
    effect (prime f o) o.heap = (arm f o).map fun r => (r,r.heap) := by
  rw [prime,Flow.Linear.sequence,chain_eq,arm]
  cases PromiseMethod.chain o.state.world o.group.cap.dest f.links with
  | none => rfl
  | some p =>
    obtain ⟨id,w⟩ := p
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
    rw [Flow.Linear.sequence,receive_eq]
    cases singleStep f.kind o.heap (o.state.replace w) <;> rfl

def launch (f : File) : Code Heap Ready :=
  match f.change with
  | .inherited hook => (inherited f.kind hook).bind (subscribe f)
  | .indexed v => (indexed f.kind v).bind (prime f)

theorem launch_eq (f : File) :
    effect (launch f) initial = f.launch.map fun r => (r,r.heap) := by
  rw [launch,File.launch]
  cases f.change with
  | inherited hook =>
    dsimp only
    rw [Flow.Linear.sequence,inherited_eq]
    cases opening f.kind hook with
    | none => rfl
    | some o => exact subscribe_eq f o
  | indexed v =>
    dsimp only
    rw [Flow.Linear.sequence,indexed_eq]
    cases beginIndexed f.kind v with
    | none => rfl
    | some o => exact prime_eq f o

theorem launch_iff {f : File} {r : Ready} :
    Flow.VM.Trace expansion (Flow.VM.start (launch f) initial)
      (Flow.VM.start (.done r) r.heap) ↔ f.launch = some r := by
  rw [Flow.Linear.trace_iff,launch_eq]
  constructor
  · cases f.launch with
    | none => exact fun h => nomatch h
    | some t => intro h; cases h; rfl
  · intro h; rw [h]; rfl

end JsProof.Test262.AsyncPromisePrototypeComposition
