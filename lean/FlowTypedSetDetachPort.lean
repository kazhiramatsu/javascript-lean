import FlowTypedSetGateLookup
import FlowTypedTransferConvert
import Test262TypedSetDetach

/-! During offset conversion the original valueOf can release either
buffer. The side of the failed validation is checked separately from
the error kind. Any unexpected call or length access leaves evidence. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetDetachComposition
open TypedSetDetach
open Objects.TypedArrays (Element Capacity)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open TypedArrayStates (Layout targetId target bufferId)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedSetDetach.Program} {k : Family}
  {f : Factory} {e : Element} {z : End State}
open TypedSetGate.Id (valueOf first thrower obj)
open TypedTransferPlans (number number_effect)

def convert : Code Memory (Objects.Completion V) :=
  .read fun h => .write (detach h) <| .read fun t =>
    .write {t with extra:={t.extra with count:=t.extra.count+1}} (.done (.normal .undef))

def getter : Code Memory (Objects.Completion V) :=
  .read fun h =>
    let (id,t) := h.allocate TypedSetGate.errorObject
    .write {t with extra:={t.extra with accessed:=true}} (.done (.throwValue (.object id)))

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun fn self args =>
  if fn = valueOf ∧ self = .object first ∧ args = [] then convert
  else if fn = thrower ∧ self = .object obj ∧ args = [] then getter
  else .read fun h => .write {h with extra:={h.extra with bad:=true}} (.done .typeError)

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire call := by
  intro fn self args h result t
  rw [Flow.Linear.runs_iff]
  change _ ↔ some (call fn self args h) = some (result,t)
  unfold fire call
  by_cases called : fn = valueOf ∧ self = .object first ∧ args = []
  · rw [ite_eq_left called,ite_eq_left called]; rfl
  rw [ite_eq_right called,ite_eq_right called]
  by_cases got : fn = thrower ∧ self = .object obj ∧ args = []
  · rw [ite_eq_left got,ite_eq_left got]; rfl
  · rw [ite_eq_right got,ite_eq_right got]; rfl

def callable (v : V) := decide (v = .object thrower ∨ v = .object valueOf)

def port : Flow.TypedTransfer.Port State where
  fire := fire
  number := number fire callable
  box v := match v with
    | .object i => .done (.normal i)
    | _ => .blocked "unsupported boxing"
  put _ _ _ := .blocked "unexpected indexed write"
  copy _ _ _ _ := .blocked "unexpected bulk copy"

theorem models (p : TypedSetDetach.Program) : Flow.TypedTransfer.Models port (ops p) := by
  refine ⟨dispatches,number_effect dispatches callable,?_,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  intro v h
  cases v <;> rfl

theorem released (h : Memory) :
    Trace (fire valueOf (.object first) []) h (.normal .undef)
      {detach h with extra:={(detach h).extra with count:=h.extra.count+1}} :=
  Flow.VM.execution_iff.mpr ((dispatches _ _ _).mpr rfl)

end JsProof.Test262.TypedSetDetachComposition
