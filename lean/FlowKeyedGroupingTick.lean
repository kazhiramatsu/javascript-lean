import FlowKeyedConstructionClose
import ObjectKeyedGroupLaws

/-!
The callback receives the value and index after the preceding groups.
Map keys bypass ToPropertyKey. Object keys, acquisition and next are
program parameters. On overflow or a callback or key error the close
path keeps the pending completion and all effects of return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGrouping
open Objects Flow.Linear
open Keyed.Groups (Mode Stage Frame Origin End Methods Request)
open KeyedGate (Trace)
variable {S : Type} {m : Mode} {ops : Methods S} {req : Request}
  {h t : Heap S} {p q : Frame m} {n : Nat} {out : End S m}


abbrev V := Objects.Value

structure Actions (S : Type) where
  acquire : V → Code (Heap S) (Objects.Completion ObjectId)
  next : ObjectId → Code (Heap S) (Objects.Completion (Option V))
  convert : V → Code (Heap S) (Objects.Completion Key)

structure Models (a : Actions S) (ops : Methods S) : Prop where
  acquire : ∀ v h, effect (a.acquire v) h = ops.iterator v h
  next : ∀ i h, effect (a.next i) h = ops.next i h
  convert : ∀ v h, effect (a.convert v) h = ops.toPropertyKey v h

variable {a : Actions S}

def close (ops : Methods S) (i : ObjectId) (why : Keyed.Constructor.Reason) :
    Code (Heap S) (Objects.Completion Unit) :=
  (KeyedConstruction.close ops.effects i why).bind fun _ => .done (Keyed.Groups.pending why)

theorem close_eq (ops : Methods S) (i : ObjectId) (why : Keyed.Constructor.Reason) (h : Heap S) :
    effect (close ops i why) h =
      Assignment.Closing.close ops.effects h i (Keyed.Groups.pending why) := by
  rw [close,Flow.Linear.sequence,KeyedConstruction.close_eq]
  unfold Assignment.Closing.close
  cases Objects.get ops.effects.call h i Assignment.Closing.returnKey (.object i) h.nodes.length
    <;> cases why <;> rfl

def process (a : Actions S) (it cb : ObjectId) (v k : V) :
    (mode : Mode) → Frame mode → Code (Heap S) (Frame mode)
  | .collection,f => .done (f.group it cb v (Keyed.canonical k) (Keyed.Groups.collection k))
  | .property,f => (a.convert k).bind fun r => .done (Keyed.Groups.afterKey f it cb v r)

theorem process_eq (ok : Models a ops) (it cb : ObjectId) (v k : V) (p : Frame m) (h : Heap S) :
    effect (process a it cb v k m p) h = Keyed.Groups.process ops h it cb v k m p := by
  cases m with
  | collection => rfl
  | property =>
    rw [process,Flow.Linear.sequence,ok.convert,Keyed.Groups.process]
    rfl

def tick (req : Request) (ops : Methods S) (a : Actions S) (p : Frame m) :
    Code (Heap S) (Frame m) :=
  match p.stage with
  | .start => .read fun h => .done (p.move (Keyed.Groups.select h ops req))
  | .acquire cb => (a.acquire req.items).bind fun r => .done (p.move (Keyed.Groups.arrive cb r))
  | .pull it cb =>
    if Keyed.Groups.maxIndex ≤ Keyed.Groups.count p.rows then
      .done (p.move (.close it .overflow .typeError))
    else (a.next it).bind fun r => .done (p.move (Keyed.Groups.yieldStep it cb r))
  | .visit it cb v =>
    (KeyedConstruction.dispatch ops.effects cb .undef (Keyed.Groups.args p v)).bind fun r =>
      .done (p.move (Keyed.Groups.afterCall it cb v r))
  | .convert it cb v k => process a it cb v k m p
  | .close it origin why => (close ops it why).bind fun r => .done (p.move (.stop origin r))
  | .stop .. => .blocked "already stopped"

theorem tick_eq (ok : Models a ops) (req : Request) (p : Frame m) (h : Heap S) :
    effect (tick req ops a p) h = Keyed.Groups.tick req ops h p := by
  rw [tick,Keyed.Groups.tick]
  cases p.stage with
  | start | stop | visit => rfl
  | acquire => dsimp only;rw [Flow.Linear.sequence,ok.acquire];rfl
  | pull =>
    dsimp only
    split
    · rfl
    · rw [Flow.Linear.sequence,ok.next];rfl
  | convert => exact process_eq ok ..
  | close => dsimp only;rw [Flow.Linear.sequence,close_eq];rfl

theorem tick_iff (ok : Models a ops) :
    Trace (tick req ops a p) h q t ↔ Keyed.Groups.Step req ops h p t q := by
  rw [Trace,trace_iff,tick_eq ok,Keyed.Groups.tick_iff]

end JsProof.Test262.KeyedGrouping
