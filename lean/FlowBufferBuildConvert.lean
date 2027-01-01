import FlowBufferConvert
import FlowClassOrdinaryGet
import FlowDataViewEvents
import Test262BufferBuild

/-!
Argument conversion uses the projected callable set, ordinary
prototype searches and the actual valueOf and toString callbacks.
The same heap carries accessor effects to later construction phases.
An absent operation has no trace. A thrown value returns its heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferBuildComposition
open Values Objects Objects.Buffers Objects.Buffers.Build Flow.Linear BufferBuild
open DataViewFlow (Trace)
variable {r : Request} {h t : State} {host : Host} {v : Objects.Value} {err : Build.Error}
  {fresh : Fresh} {c : Case} {p xs ys : BufferBuild.Program}
  {strict : Bool} {receipt : Step Fresh} {results : List (Step Fresh)}


abbrev Action (A : Type) := Code State (Except Build.Error A)

variable {A B : Type}

def getterPlan (r : Request) : Flow.OrdinaryAccess.Dispatcher (List Event) Empty Empty :=
  fun id self args => Flow.ObjectEffect.lift fun h => some (getter r id self args h)

theorem getters (r : Request) :
    Flow.OrdinaryAccess.Dispatches machine (getterPlan r) (getter r) :=
  fun _ _ _ => Flow.ObjectEffect.atomic _

def methods (r : Request) : Flow.Coercion.Methods (List Event) Empty Empty :=
  {get := fun i k => Flow.OrdinaryAccess.get (getterPlan r) i k (.object i) 3
   callable := (ops r).conversion.callable
   call := fun fn self args => Flow.ObjectEffect.lift fun h => callback r h fn self args}

theorem models (r : Request) :
    Flow.Coercion.Models machine (methods r) (ops r).conversion :=
  ⟨fun i k => Flow.OrdinaryAccess.get_iff (getters r) i k (.object i) 3,
   fun _ _ => rfl,fun _ _ _ => Flow.ObjectEffect.atomic _⟩

def takeReply (x : Code State (Objects.Completion A)) : Action A :=
  x.bind fun
    | .normal y => .done (.ok y)
    | .typeError => .done (.error .type)
    | .throwValue e => .done (.error (.thrown e))

theorem reply_eq (x : Code State (Objects.Completion A)) (h : State) :
    effect (takeReply x) h = (effect x h).map capture := by
  rw [takeReply,Flow.Linear.sequence]
  cases effect x h with
  | none => rfl
  | some pair => obtain ⟨result,t⟩ := pair; cases result <;> rfl

def chain (first : Action A) (k : A → Action B) : Action B :=
  first.bind fun
    | .ok a => k a
    | .error e => .done (.error e)

theorem chain_eq {first : Action A} {k : A → Action B} {firstResult : Option (Step A)}
    {f : A → State → Option (Step B)} (one : effect first h = firstResult)
    (rest : ∀ a s, effect (k a) s = f a s) :
    effect (chain first k) h = Build.next firstResult f := by
  rw [chain,Flow.Linear.sequence,one]
  cases firstResult with
  | none => rfl
  | some pair =>
    obtain ⟨result,t⟩ := pair
    cases result with
    | error => rfl
    | ok a => exact rest a t

def quantity (r : Request) (v : Objects.Value) : Action Nat :=
  chain (takeReply (BufferConversion.numeric (methods r) (ops r) v)) fun x =>
    match DataViews.toIndex x with
    | .ok n => .done (.ok n)
    | .error _ => .done (.error .range)

theorem quantity_eq (r : Request) (v : Objects.Value) (h : State) :
    effect (quantity r v) h = Build.convert r v h := by
  rw [quantity,Build.convert]
  apply chain_eq
  · rw [reply_eq,BufferConversion.numeric_eq (models r)];rfl
  · intro x t
    rw [Build.index]
    cases DataViews.toIndex x <;> rfl

theorem converted {result : Except Build.Error Nat} :
    Trace (quantity r v) h result t ↔ Converted r v h (result,t) := by
  rw [Trace,trace_iff,quantity_eq,Build.convert_iff]

end JsProof.Test262.BufferBuildComposition
