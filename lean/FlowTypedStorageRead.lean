import FlowTypedArrayMember
import FlowTypedIndexQuery
import FlowClassLinearFallback

/-! A numeric lookup decodes its own bytes without falling back to a
prototype. Ordinary keys share the VM's prototype walk and getter calls. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStorage
open Flow.Linear (Code machine effect expansion effect_of_implements)
open Objects (Heap Calls Key)
open TypedArrayIndex (Snapshot)
open TypedIntrinsic (dispatch dispatches)
variable {S : Type} {a : Snapshot} {h t : Heap S} {call : Calls S}
  {key : Key} {receiver : Objects.Value} {fuel : Nat} {out : Objects.Completion Objects.Value}
open TypedArrayIndexComposition (descriptor descriptor_eq)

def read (call : Calls S) (a : Snapshot) (key : Key) (receiver : Objects.Value)
    (fuel : Nat) : Code (Heap S) (Objects.Completion Objects.Value) :=
  Flow.Linear.fetch (TypedArrayIndex.route key) fun
    | .ordinary => Flow.OrdinaryAccess.get (dispatch call) a.record.id key receiver fuel
    | .numeric n => Flow.Linear.ask (descriptor a n) (Flow.OrdinaryAccess.read (dispatch call) receiver)

theorem read_effect (call : Calls S) (a : Snapshot) (key : Key) (receiver : Objects.Value)
    (fuel : Nat) (h : Heap S) :
    effect (read call a key receiver fuel) h = TypedArrayIndex.fetch call a h key receiver fuel := by
  rw [read,TypedArrayIndex.fetch,TypedArrayIndex.select]
  cases TypedArrayIndex.route key with
  | none => rfl
  | some route =>
    cases route with
    | ordinary =>
      exact effect_of_implements
        (Flow.OrdinaryAccess.get_iff (dispatches call) a.record.id key receiver fuel) h
    | numeric n =>
      dsimp only [Flow.Linear.fetch]
      rw [Flow.Linear.ask_eq,descriptor_eq]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect_of_implements (Flow.OrdinaryAccess.read_iff (dispatches call) receiver _)]
      cases a.descriptor n <;> rfl

def Read (call : Calls S) (a : Snapshot) (h : Heap S) (key : Key)
    (receiver : Objects.Value) (fuel : Nat) (out : Objects.Completion Objects.Value) (t : Heap S) :=
  Flow.VM.Trace expansion (Flow.VM.start (read call a key receiver fuel) h)
    (Flow.VM.start (.done out) t)

theorem read_iff : Read call a h key receiver fuel out t ↔
    TypedArrayIndex.fetch call a h key receiver fuel = some (out,t) := by
  rw [Read,Flow.Linear.trace_iff,read_effect]

end JsProof.Test262.TypedStorage
