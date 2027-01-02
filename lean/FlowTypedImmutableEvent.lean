import FlowTypedImmutableAttempt
import FlowSeries

/-! The event order includes the eager assertion messages, even for
successful comparisons. Every event is executed against the preceding
state, including repeated reads of index zero. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch effect)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {i : Nat}
open Objects.Properties (Fields)
open TypedArrayWrite (Layout State Primitive fromHeap fromView)
variable {fields : Fields} {c : Layout} {hook : Primitive S} {s t : State S}
  {reply : Objects.Completion Bool}
open Objects.Assign (indexKey)
open Objects.Properties (Hooks)
open TypedImmutableDefine (Event observed readBack Defined Probe Mask Change edited bag order zero)
open TypedImmutableIndex (frozen)
open Values (Text)
open Flow.Linear (machine)
variable {m : Mask} {d : Change} {b reflect bad answer : Bool} {alt : Text}
  {hooks : Hooks S} {event : Event}
open Flow.Linear (ask ask_iff require require_iff)
open Flow (Runs)
open TypedImmutableDefine (Message)

def Seen (lock : Protection) (a : Snapshot) (m : Mask) (d : Change) (b : Bool)
    (alt : Text) : Event → Prop
  | .reflect answer => Apply lock a (edited m d b alt) answer
  | .describe => ∃ u, Message (bag m d b alt) u ∧ Trace (message (bag m d b alt)) () u ()
  | .get => Current lock a b
  | .direct bad => ∃ accepted, Apply lock a (edited m d b alt) accepted ∧
      TypedArrayWrite.orThrow a.record.id (.normal accepted) =
        if bad then .typeError else .normal (.object a.record.id)

theorem seen_iff : Seen lock a m d b alt event ↔ observed lock a m d b alt event := by
  cases event with
  | reflect => exact apply_iff
  | describe => exact ⟨fun ⟨u,msg,_⟩ => ⟨u,msg⟩,fun ⟨u,msg⟩ => ⟨u,msg,described msg⟩⟩
  | get => exact current_iff
  | direct => exact ⟨fun ⟨v,ok,eq⟩ => ⟨v,apply_iff.mp ok,eq⟩,
      fun ⟨v,ok,eq⟩ => ⟨v,apply_iff.mpr ok,eq⟩⟩

def action (lock : Protection) (hook : Primitive S) (c : Layout) (hooks : Hooks S)
    (i : Nat) (big : Bool) : Event → Code (State S) Unit
  | .reflect answer => reflectStep lock hook c hooks i answer
  | .direct failed => directStep lock hook c hooks i failed
  | .describe => .read fun s =>
    fetch (s.heap.node i) fun obj => ask (message obj) fun _ => .done ()
  | .get => .read fun s =>
    ask (ImmutableProbe.own lock (c.snapshot s) s.heap (indexKey 0)) fun desc =>
      require (desc = some (frozen (zero big))) (.done ())

theorem event_run (hooks : Hooks S) (hook : Primitive S) (here : h.node i = some (bag m d b alt))
    (read : Gather (bag m d b alt) (edited m d b alt)) (signal : Seen lock a m d b alt event) :
    Runs machine (action lock hook (fromView a) hooks i b event) (fromHeap a h) () (fromHeap a h) := by
  cases event with
  | reflect => exact reflected hooks hook here read signal
  | direct =>
    obtain ⟨v,ok,eq⟩ := signal
    exact direct hooks hook here read ok eq
  | describe =>
    obtain ⟨_,_,run⟩ := signal
    apply Runs.read
    change Runs machine (fetch (h.node i) _) _ _ _
    rw [here,fetch]
    exact ask_iff.mpr ⟨_,run,.done⟩
  | get => exact .read (ask_iff.mpr ⟨_,signal S h,require_iff.mpr ⟨rfl,.done⟩⟩)

theorem ordered {xs : List Event} (hooks : Hooks S) (hook : Primitive S)
    (here : h.node i = some (bag m d b alt)) (read : Gather (bag m d b alt) (edited m d b alt))
    (all : ∀ ev ∈ xs, Seen lock a m d b alt ev) :
    Trace (Flow.Series.compile (action lock hook (fromView a) hooks i b) xs)
      (fromHeap a h) () (fromHeap a h) := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs with
  | nil => exact .done
  | cons head tail ih =>
    exact Flow.Series.cons.mpr
      ⟨_,event_run hooks hook here read (all head (.head _)),ih fun x mem => all x (.tail _ mem)⟩

end JsProof.Test262.ImmutableDefineFlow
