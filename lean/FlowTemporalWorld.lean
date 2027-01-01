import FlowSeries
import ObjectTemporalPayload
import Test262IntrinsicOwnMaterialize

/-!
Shared execution substrate for Temporal scripts. Keep ordinary objects,
per-object payloads and fresh symbol identities in the same state. The
lookup below observes the actual heap, with callback execution disabled
for the data slots whose Reads evidence is universal in the callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWorld
open Objects Objects.Temporal
open IntrinsicOwn (Reads)
open GeneratorMeta (V)
open Flow (Runs)

abbrev Code (S A : Type) := Flow.Plan (World S) Empty Unit A
abbrev Machine (S : Type) := Flow.System (World S) Empty Unit
abbrev expansion {S : Type} : Flow.Expansion (World S) Empty Unit := Empty.elim
abbrev system {S : Type} : Machine S := Flow.plain expansion

variable {S A B : Type} {sys : Machine S} {w t u : World S} {a b : A}
  {f : Code S A} {i : ObjectId} {k : Key} {v : V}

def Trace (p : Code S A) (w : World S) (a : A) (t : World S) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start p w) (Flow.VM.start (.done a) t)

theorem trace_iff : Trace f w a t ↔ Runs system f w a t := Flow.VM.execution_iff

theorem deterministic (first : Runs sys f w a t) (second : Runs sys f w b u) :
    a = b ∧ t = u := by
  induction first generalizing u with
  | done => cases second; exact ⟨rfl,rfl⟩
  | read _ ih => cases second with | read ran => exact ih ran
  | write _ ih => cases second with | write ran => exact ih ran
  | request => contradiction

theorem unique (first : Trace f w a t) (second : Trace f w b u) : a = b ∧ t = u :=
  deterministic (trace_iff.mp first) (trace_iff.mp second)

theorem bind_iff {next : A → Code S B} {out : B} :
    Trace (f.bind next) w out t ↔ ∃ x mid, Trace f w x mid ∧ Trace (next x) mid out t := by
  rw [trace_iff,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr trace_iff.symm trace_iff.symm

def ensure (test : Bool) : Code S Unit :=
  if test then .done () else .blocked "Temporal script expectation failed"

theorem ensure_iff {test : Bool} :
    Runs sys (ensure test) w () t ↔ test = true ∧ w = t := by
  cases test with
  | true => exact ⟨fun ok => by cases ok; exact ⟨rfl,rfl⟩,fun ⟨_,eq⟩ => by cases eq; exact .done⟩
  | false => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩

def seq (first : Code S Unit) (after : Code S A) : Code S A :=
  first.bind fun _ => after

theorem seq_iff {x : Code S Unit} :
    Runs sys (seq x f) w a t ↔ ∃ u, Runs sys x w () u ∧ Runs sys f u a t := by
  rw [seq,Runs.bind_iff]
  exact ⟨fun ⟨⟨⟩,_,head,tail⟩ => ⟨_,head,tail⟩,fun ⟨_,head,tail⟩ => ⟨(),_,head,tail⟩⟩

def load (i : ObjectId) (k : Key) : Code S V :=
  .action (fun w => do
    let (.normal v,h) ← Objects.get (fun _ _ _ h => (.typeError,h)) w.heap i k (.object i) 1
      | none
    return (v,{w with heap := h})) "expected an own Temporal slot"

theorem loaded (known : Reads w.heap i k v) : Runs sys (load i k) w v w := by
  apply Runs.action_iff.mpr
  rw [get_iff.mp (known (fun _ _ _ h => (.typeError,h)))]
  rfl

def slot (i : ObjectId) (k : Key) (expected : V) : Code S Unit :=
  (load i k).bind fun value => ensure (decide (value = expected))

theorem slot_ok (known : Reads w.heap i k v) : Runs sys (slot i k v) w () w :=
  Runs.bind (loaded known) (ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩)

theorem slot_iff {x : V} (known : Reads w.heap i k v) :
    Runs sys (slot i k x) w () t ↔ v = x ∧ w = t := by
  rw [slot,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,seen⟩
    obtain ⟨rfl,rfl⟩ := deterministic got (loaded known)
    obtain ⟨yes,rfl⟩ := ensure_iff.mp seen
    exact ⟨of_decide_eq_true yes,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact Runs.bind_iff.mp (slot_ok known)

def allocate (o : Object) (payload : Option Payload := none) : Code S ObjectId :=
  .read fun w => .write (w.push o payload) (.done w.heap.nodes.length)

theorem allocate_iff {o : Object} {payload : Option Payload} :
    Runs sys (allocate o payload) w i t ↔
      w.heap.nodes.length = i ∧ w.push o payload = t :=
  Runs.read_iff.trans (Runs.write_iff.trans Runs.done_iff)

end JsProof.Test262.TemporalWorld
