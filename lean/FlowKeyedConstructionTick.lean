import FlowKeyedConstructionClose

/-!
A constructor transition performs one field read, method call, jump
or close. Denial leaves the heap intact. Both getter and call effects
are visible to the chosen continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedConstruction
open Objects Flow.Linear
open Keyed.Constructor (Context Frame Action Origin Reason End)
open Assignment.Closing (Hooks)
open KeyedGate (Trace)
variable {S : Type} {ops : Hooks S} {ctx : Context} {h t : Heap S}
  {i : ObjectId} {p q : Frame} {n : Nat} {out : End S}


abbrev V := Objects.Value
abbrev Reply := Objects.Completion V

def call (ops : Hooks S) (i : ObjectId) (args : List V) : V → Code (Heap S) Reply
  | .object fn => .read fun h =>
    if ops.callable h fn then dispatch ops fn (.object i) args else .done .typeError
  | _ => .done .typeError

theorem call_eq (ops : Hooks S) (i : ObjectId) (args : List V) (v : V) (h : Heap S) :
    effect (call ops i args v) h = some (Keyed.Constructor.call ops h i args v) := by
  cases v with
  | object fn =>
    rw [call,effect,Keyed.Constructor.call]
    split <;> rfl
  | _ => rfl

def execute (ops : Hooks S) : Action → Code (Heap S) Frame
  | .terminal => .blocked "constructor already stopped"
  | .jump q => .done q
  | .read i k ok bad => (read ops i k).bind fun r =>
    .done (Keyed.Constructor.dispatch ok bad r)
  | .invoke fn self args ok bad => (call ops self args fn).bind fun r =>
    .done (Keyed.Constructor.dispatch ok bad r)
  | .close i stage prior => (close ops i prior).bind fun r => .done (.stop stage r)

theorem execute_eq (ops : Hooks S) (a : Action) (h : Heap S) :
    effect (execute ops a) h = Keyed.Constructor.perform ops h a := by
  cases a with
  | terminal | jump => rfl
  | read => rw [execute,Flow.Linear.sequence,read_eq,Keyed.Constructor.perform];rfl
  | invoke => rw [execute,Flow.Linear.sequence,call_eq,Keyed.Constructor.perform];rfl
  | close => rw [execute,Flow.Linear.sequence,close_eq,Keyed.Constructor.perform];rfl

def tick (ctx : Context) (ops : Hooks S) (p : Frame) : Code (Heap S) Frame :=
  .read fun h => execute ops (Keyed.Constructor.action ctx ops h p)

theorem tick_eq (ctx : Context) (ops : Hooks S) (p : Frame) (h : Heap S) :
    effect (tick ctx ops p) h = Keyed.Constructor.tick ctx ops h p :=
  execute_eq ..

theorem tick_iff : Trace (tick ctx ops p) h q t ↔ Keyed.Constructor.Step ctx ops h p t q := by
  rw [Trace,trace_iff,tick_eq,Keyed.Constructor.tick_iff]

end JsProof.Test262.KeyedConstruction
