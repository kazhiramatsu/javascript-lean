import FlowTypedSetGateLookup
import FlowTypedTransferConvert

/-! Failed offset or length conversion can call an inherited valueOf
before invoking the thrower. Record the receiver of each call and
allocate precisely the error object that is eventually observed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGateComposition
open TypedSetGate
open Objects.TypedArrays (Element Capacity)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open TypedArrayStates (Layout targetId target bufferId)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedSetGate.Program} {k : Family} {c : Call}
  {f : Factory} {e : Element} {z : End State}
open Flow.Linear (emit_effect)
open TypedTransferPlans (number number_effect)

def fail (self : V) : Code Memory (Objects.Completion V) :=
  .read fun h =>
    .write (emit h (.fail self)) <| .read fun logged =>
      let (id,t) := logged.allocate errorObject
      .write {t with extra:={t.extra with error:=some id}} (.done (.throwValue (.object id)))

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun fn self args =>
  if args ≠ [] then Flow.Linear.emit bad
  else if fn = Id.valueOf then
    match self with
    | .object _ => .read fun h => .write (emit h (.inherited self)) (.done (.normal self))
    | _ => Flow.Linear.emit bad
  else if fn = Id.thrower then fail self
  else Flow.Linear.emit bad

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire call := by
  intro fn self args h result t
  rw [Flow.Linear.runs_iff]
  change _ ↔ some (call fn self args h) = some (result,t)
  unfold fire call
  by_cases actual : args ≠ []
  · rw [ite_eq_left actual,ite_eq_left actual,emit_effect]
  rw [ite_eq_right actual,ite_eq_right actual]
  by_cases inherited : fn = Id.valueOf
  · rw [ite_eq_left inherited,ite_eq_left inherited]
    cases self <;> rfl
  rw [ite_eq_right inherited,ite_eq_right inherited]
  by_cases raises : fn = Id.thrower
  · rw [ite_eq_left raises,ite_eq_left raises]; rfl
  · rw [ite_eq_right raises,ite_eq_right raises]; rfl

def callable (v : V) := decide (v = .object Id.thrower ∨ v = .object Id.valueOf)

def port : Flow.TypedTransfer.Port State where
  fire := fire
  number := number fire callable
  box v := .action (fun h => box h v) "unsupported boxing"
  put _ _ _ := .blocked "unexpected indexed write"
  copy _ _ _ _ := .blocked "unexpected bulk copy"

theorem models (k : Family) (c : Call) : Flow.TypedTransfer.Models port (ops k c) :=
  ⟨dispatches,number_effect dispatches callable,fun _ _ => Flow.Linear.action _ _ _,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem no_write (k : Family) (c : Call) (h : Memory) (id index : Nat) (v : V)
    (rc : Objects.Completion Unit) (t : Memory) :
    ¬Trace (port.put id index v) h rc t := by
  rw [Trace,Flow.Linear.trace_iff,(models k c).put]
  intro bad; cases bad

end JsProof.Test262.TypedSetGateComposition
