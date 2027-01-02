import JModelImmutableWindowGate
import Test262BufferWindow
import FlowLinearStore
import FlowSeries

/-!
Boundary coercions execute marks in order on the receiver and the
callback's world. Successful marks also witness the valueOf lookup
and call in the original conversion heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableWindowHooks
open Test262 Objects Objects.Buffers Objects.Buffers.Lock
open Objects.Buffers.Lock.Window
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Test262.BufferWindow
open Flow.Linear (store)
open ImmutableMachine (put update)
open ImmutableWindowGate (ConvertPlan Implements)
variable {b t : Buffer} {s u : World} {marks : List Mark}

def mark (x : Mark) : Code (Buffer × World) Unit :=
  put fun (b,s) => BufferWindow.action x b s

theorem put_eq (f : S → Option S) (s : S) : store (put f) s = f s := by
  rw [put,Flow.Linear.store_read]
  cases f s <;> rfl

def changes := Flow.Series.compile mark

theorem changes_eq (xs : List Mark) (b : Buffer) (s : World) :
    store (changes xs) (b,s) = actions xs b s := by
  induction xs generalizing b s with
  | nil => rfl
  | cons x xs ih =>
    rw [changes,Flow.Series.compile,Flow.Linear.store_then,mark,put_eq,actions]
    dsimp only
    cases BufferWindow.action x b s with
    | none => rfl
    | some pair =>
      obtain ⟨next,state⟩ := pair
      exact ih next state

theorem changes_iff :
    Ends (changes marks) (b,s) () (t,u) ↔ actions marks b s = some (t,u) := by
  rw [AsyncMachine.relation,Flow.Linear.store_iff,changes_eq]

def argument : BufferWindow.Input → ConvertPlan World
  | .omitted => .done (.ok none)
  | .plain v => .done (.ok (some v))
  | .hook effects v => (changes effects).bind fun _ => .done (.ok (some v))

theorem realizes (arg : BufferWindow.Input) : Implements (argument arg) arg.run := by
  intro b s
  cases arg with
  | omitted | plain => rfl
  | hook effects v =>
    rw [argument,Flow.Linear.resume,changes_eq,BufferWindow.Input.run,callback]
    cases actions effects b s with
    | none => rfl
    | some pair => obtain ⟨_,_⟩ := pair; rfl

theorem invokes {v : Values.Number} {r : Except Fault (Option Values.Number)}
    (ran : Ends (argument (.hook marks v)) (b,s) r (t,u)) :
    r = .ok (some v) ∧ Ends (changes marks) (b,s) () (t,u) ∧
      let methods := ops marks v
      Objects.Strings.Coerced methods (heap b s) (.object 0) .number methods.codec.asNumber
        (.normal v,heap t u) := by
  rw [argument,ImmutableMachine.next] at ran
  obtain ⟨pair,steps,done⟩ := ran
  obtain ⟨rfl,rfl⟩ := AsyncMachine.unique done (AsyncMachine.relation.mpr .done)
  exact ⟨rfl,steps,converted (changes_iff.mp steps)⟩

end JsProof.JSCert.Registered.ImmutableWindowHooks
