import JModelModuleResourceQueue
import Test262ModuleResourceScopes

/-!
Select a disposer from the object in the current heap. The direct,
adapted and synchronous branches use the same captured receiver. Popping
a block checks the exact record list and restores any outer environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ResourceScopes
open Test262 Test262.ModuleResource Objects Objects.Resources Values
open Flow (Runs)
open Flow.Linear (machine Code effect fetch insist)
open ResourceQueue (Immediate Finished immediate_iff finished_iff)

variable {m : Mode} {ns : List Nat} {v : Datum} {k : Resources.Kind}

def choose (k : Resources.Kind) (x : Objects.Value) :
    Code (State Unit) (Objects.Completion (Option Entry)) :=
  .action (select ops k x) "unsupported disposer"

theorem choose_iff {x : Objects.Value} {s t : State Unit} {r : Objects.Completion (Option Entry)} :
    Runs machine (choose k x) s r t ↔ select ops k x s = some (r,t) := Runs.action_iff

structure Exited (m : Mode) (ns : List Nat) (v : Datum) : Prop where
  selected : Runs machine (choose m.kind (.object 0)) (literal m.symbol)
    (.normal (some m.entry)) (literal m.symbol)
  dispatched : Dispatch m
  receiver : m.entry.invocation = some call
  sync : m.kind = .sync → ns = [] ∧ syncCall m.entry = some call
  wrapped : m = .adapted → v = .undef ∧
    reply true (.ok (.primitive v)) = .awaitValue (.ok .undef)
  pending : m.kind = .async → v = .undef → Finished ns
  primitive : m.kind = .async → ns = [] → Immediate v
  resumed : m.kind = .async →
    let (c,_) := continueWith 2 {todo := []} (.ok (.primitive v)) true (literal m.symbol)
    c.hasAwaited = true ∧ next c = .done (.ok .undef)

theorem exited_iff : Exited m ns v ↔ Exits m ns v := by
  constructor
  · intro h
    exact ⟨choose_iff.mp h.selected,h.dispatched,h.receiver,h.sync,h.wrapped,
      fun async undef => finished_iff.mp (h.pending async undef),
      fun async empty => immediate_iff.mp (h.primitive async empty),h.resumed⟩
  · intro h
    exact ⟨choose_iff.mpr h.captured,h.invoked,h.receiver,h.sync,h.wrapped,
      fun async undef => finished_iff.mpr (h.pending async undef),
      fun async empty => immediate_iff.mpr (h.primitive async empty),h.resumed⟩

def Nullish (k : Resources.Kind) : Prop :=
  (∀ h : State Unit,
    Runs machine (choose k (.primitive .null)) h (.normal (emptyList k).head?) h ∧
    Runs machine (choose k .undef) h (.normal (emptyList k).head?) h) ∧
  match k with
  | .sync => emptyList k = []
  | .async =>
    next {todo := emptyList k} = .wait {todo := [],hasAwaited := true} ∧
    Immediate .undef ∧ next {todo := [],hasAwaited := true} = .done (.ok .undef)

theorem nullish_iff : Nullish k ↔ NullExit k := by
  unfold Nullish NullExit
  apply and_congr
  · apply forall_congr'; intro h
    exact and_congr choose_iff choose_iff
  · cases k
    · exact Iff.rfl
    · exact and_congr Iff.rfl (and_congr immediate_iff Iff.rfl)

def block (k : Resources.Kind) : Code ModuleResource.Env Unit :=
  .read fun s =>
  fetch (ModuleResource.bind k (.primitive .null) s) fun outer =>
  .write outer <| .read fun a =>
  fetch (ModuleResource.bind k .undef a) fun inner =>
  .write inner <| .read fun b =>
  fetch (pop b (emptyList k)) fun after =>
  .write after <| .read fun c =>
  insist (decide (ModuleResource.lookup c = some (.primitive .null))) <|
  fetch (ModuleResource.bind k (.object 0) c) fun inside =>
  .write inside <| .read fun d =>
  insist (decide (ModuleResource.lookup d = some (.object 0))) <|
  fetch (pop d [(blockMode k).entry]) fun endBlock =>
  .write endBlock <| .read fun e =>
  fetch (pop e (emptyList k)) fun final => .write final (.done ())

theorem block_iff {s t : ModuleResource.Env} :
    Runs machine (block k) s () t ↔ blocks k s = some t := by
  rw [Flow.Linear.runs_iff,restores]
  have eq : effect (block k) s = some ((),s) := by cases k <;> rfl
  rw [eq]
  constructor <;> intro h <;> cases h <;> rfl

def Evaluated : ModuleResource.Scope → Prop
  | .bare kind => Nullish kind
  | .blocks kind =>
    Nullish kind ∧ (∀ s, Runs machine (block kind) s () s) ∧
    (blockMode kind).kind = kind ∧ (blockMode kind).symbol = .sync ∧
    Exited (blockMode kind) [] .undef
  | .returnsNumber n => Exited .direct [] (.number (.ofNat n)) ∧
    reply false (.ok (.primitive (.number (.ofNat n)))) =
      .awaitValue (.ok (.primitive (.number (.ofNat n))))

theorem evaluated_iff {scope : ModuleResource.Scope} :
    Evaluated scope ↔ ModuleResource.Scope.Runs scope := by
  constructor
  · cases scope with
    | bare kind => intro h; exact .bare (nullish_iff.mp h)
    | blocks kind =>
      rintro ⟨nil,steps,hint,symbol,done⟩
      exact .blocks (nullish_iff.mp nil) (fun s => block_iff.mp (steps s)) hint symbol
        (exited_iff.mp done)
    | returnsNumber n => rintro ⟨run,reply⟩; exact .returnsNumber (exited_iff.mp run) reply
  · intro h
    cases h with
    | bare nil => exact nullish_iff.mpr nil
    | blocks nil steps hint symbol done =>
      exact ⟨nullish_iff.mpr nil,fun s => block_iff.mpr (steps s),hint,symbol,exited_iff.mpr done⟩
    | returnsNumber run reply => exact ⟨exited_iff.mpr run,reply⟩

end JsProof.JSCert.Registered.ResourceScopes
