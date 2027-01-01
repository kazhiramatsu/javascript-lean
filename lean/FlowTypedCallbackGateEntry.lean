import Test262TypedCallbackGate
import FlowLinear

/-! Validation precedes length capture. Invalid views do not reach
IsCallable. A zero-length valid view still tests the callback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackGateComposition
open TypedCallbackGate
open TypedArrayStates (Layout target targetId)
open Objects.TypedArrays (Element Capacity)
open TypedArrayFamily (Features Factory Visits visits_iff)
open Flow.Linear (Code effect expansion)
open Flow.VM (start)
variable {l : Layout} {cap : Capacity} {arg : Candidate} {decision : Decision}

inductive Probe where
  | receiver (id : Objects.ObjectId)
  | buffer (id : Objects.ObjectId) (capacity : Capacity)
  | length (n : Nat)
  | callable (v : Objects.Value) (yes : Bool)

abbrev Log := List Probe

def record {A : Type} (e : Probe) (next : Code Log A) : Code Log A :=
  .read fun log => .write (e::log) next

def program (l : Layout) (cap : Capacity) (arg : Candidate) : Code Log Decision :=
  let h := l.store cap
  record (.receiver targetId) <|
    match Objects.TypedArrays.read h.slots target with
    | none => .done .receiverError
    | some (id,view) =>
      let w := Objects.TypedArrays.witness h.load id view
      record (.buffer view.buffer w.capacity) <|
        if w.outOfBounds then .done .receiverError
        else
          let len := w.length.getD 0
          record (.length len) <|
            let v := arg.callback
            let yes := h.callable v
            record (.callable v yes) (.done (if yes then .continueAt len else .callbackError len))

def log (l : Layout) (cap : Capacity) (arg : Candidate) (d : Decision) (prior : Log) : Log :=
  let base := Probe.buffer l.view.buffer cap :: .receiver targetId :: prior
  match d with
  | .receiverError => base
  | .callbackError n => .callable arg.callback false :: .length n :: base
  | .continueAt n => .callable arg.callback true :: .length n :: base

def Trace (l : Layout) (cap : Capacity) (arg : Candidate) (d : Decision) :=
  Flow.VM.Trace expansion (start (program l cap arg) []) (start (.done d) (log l cap arg d []))

theorem program_eq (l : Layout) (cap : Capacity) (arg : Candidate) (prior : Log) :
    effect (program l cap arg) prior =
      some (enter l cap arg,log l cap arg (enter l cap arg) prior) := by
  dsimp only [program,enter,Objects.TypedArrays.validate]
  rw [(l.receiver cap).1]
  dsimp only
  rw [(l.receiver cap).2.2]
  cases (l.record cap).outOfBounds <;> cases (l.store cap).callable arg.callback <;> rfl

theorem trace_iff : Trace l cap arg decision ↔ enter l cap arg = decision := by
  rw [Trace,Flow.Linear.trace_iff,program_eq]
  exact ⟨fun eq => (Prod.mk.inj (Option.some.inj eq)).1,fun eq => by rw [eq]⟩

theorem detached (l : Layout) (arg : Candidate) : Trace l .detached arg .receiverError :=
  trace_iff.mpr (receiver_first l arg)

theorem rejects_iff {n : Nat}
    (validated : Objects.TypedArrays.validate (l.store cap).slots (l.store cap).load target =
      .normal (l.record cap)) (length : (l.record cap).length = some n) :
    Trace l cap arg (.callbackError n) ↔ (l.store cap).callable arg.callback = false :=
  trace_iff.trans ((rejects l cap validated length arg).trans (not_a_function l cap arg))

end JsProof.Test262.TypedCallbackGateComposition
