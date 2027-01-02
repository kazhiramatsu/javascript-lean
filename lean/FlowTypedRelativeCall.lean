import FlowTypedRelativeJoin

/-! ToIntegerOrInfinity proceeds through primitive conversion. Calling
the observable valueOf increments its private binary64 counter.
The index can also be an empty array, a function or a Symbol. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelativeComposition
open TypedRelative
open GeneratorMeta (V str)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code machine effect sequence continue_eq effect_of_implements fetch require)
open DataViewFlow (Trace)
variable {a : Snapshot} {e : Element} {f : Factory} {hook : Option TypedRelative.Hook}
  {h t : TypedRelative.Memory} {b : TypedRelative.Batch} {p : TypedRelative.Program}
  {floating : Bool} {q : TypedRelative.Query} {qs rest : List TypedRelative.Query}
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (require_eq lookup_eq)
open TypedReplacementComposition (port)

def invoke (hook : Option TypedRelative.Hook) (fn self : V) (args : List V) :
    Code TypedRelative.Memory (Objects.Completion V) :=
  require (args = []) <|
  if fn = .object 1 then .done (.normal self)
  else if self = .object 4 ∧ fn = .object 6 then joinArray self
  else if self = .object 5 ∧ fn = .object 7 then .done (.normal (str "function() {}"))
  else require (self = .object 9 ∧ fn = .object 10) <|
    fetch hook fun bound => .read fun h =>
    fetch (Compound.ArithmeticNumber.sum h.extra (.ofNat 1)) fun next =>
      .write {h with extra:=next} (.done (.normal (.primitive bound.yields)))

theorem invoke_effect (hook : Option TypedRelative.Hook) (fn self : V) (args : List V)
    (h : TypedRelative.Memory) : effect (invoke hook fn self args) h =
    TypedRelative.call hook h fn self args := by
  rw [invoke,require_eq,TypedRelative.call]
  apply continue_eq
  intro _
  by_cases first : fn = .object 1
  · rw [ite_eq_left first,ite_eq_left first]; rfl
  rw [ite_eq_right first,ite_eq_right first]
  by_cases arr : self = .object 4 ∧ fn = .object 6
  · rw [ite_eq_left arr,ite_eq_left arr,arr.1]
    exact join_effect _
  rw [ite_eq_right arr,ite_eq_right arr]
  by_cases func : self = .object 5 ∧ fn = .object 7
  · rw [ite_eq_left func,ite_eq_left func]; rfl
  rw [ite_eq_right func,ite_eq_right func,require_eq]
  apply continue_eq; intro
  apply lookup_eq; intro bound
  rw [effect]
  apply lookup_eq; intro; rfl

def callable (v : V) :=
  decide (v = .object 1 ∨ v = .object 6 ∨ v = .object 7 ∨ v = .object 10)

def methods (hook : Option TypedRelative.Hook) :
    Flow.Coercion.Methods TypedRelative.State Empty Empty :=
  { TypedTransferPlans.methods (dispatch unused) callable with call:=invoke hook }

theorem models (hook : Option TypedRelative.Hook) :
    Flow.Coercion.Models machine (methods hook) (operations hook) := by
  refine ⟨(TypedTransferPlans.methods_ok (dispatches unused) callable).get,fun _ _ => rfl,?_⟩
  intro fn self args h out t
  rw [methods,Flow.Linear.runs_iff]
  exact (congrArg (· = some (out,t)) (invoke_effect hook fn self args h)).to_iff

def truncate (hook : Option TypedRelative.Hook) (v : V) :=
  Flow.Coercion.transform ((port (fun _ => none) (methods hook) false).number v)
    (Objects.Outcome.map Objects.ArraySearch.truncate)

theorem truncated (hook : Option TypedRelative.Hook) (v : V) :
    Flow.Effect.Implements machine (truncate hook v) (fun h => convert hook h v) := by
  apply Flow.ObjectEffect.map
  intro h out t
  rw [Flow.Linear.runs_iff]
  exact (congrArg (· = some (out,t))
    ((TypedReplacementComposition.models (models hook) _ _).number v h)).to_iff

end JsProof.Test262.TypedRelativeComposition
