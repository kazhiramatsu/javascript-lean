import FlowTypedSpeciesOutput
import Test262TypedSpeciesCountImage

/-! Compile the callback against the same prepared source. The returned
column is carried into the constructor for filter, and into the writes
for both filter and map. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesCountComposition
open TypedSpecies (Memory original customId outputBuffer)
open TypedSpeciesCount
open TypedSpeciesComposition (Code Loop idle)
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Factory)
open TypedArrayIndex (Prepared)
open ByteConversions (Column)
open Objects.ArrayCallback (Method Invocation)
open Objects.DataViews (Bytes)
open Flow.Linear (machine effect fetch require)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Bytes} {h t : Memory} {u z : Loop} {fn : Body} {m : Method} {xs : Column}
open TypedArrayStates (callbackId)

def respond : Flow.Callback.Entry.Body TypedCallback.Log Body := fun fn call =>
  Flow.Linear.insist (decide (call.callback = .object callbackId)) <|
    match call.args with
    | .primitive d :: _ => fetch (fn.answer d) fun result => .done (.normal (.primitive result))
    | _ => .blocked "missing typed array value"

theorem respond_eq (fn : Body) (call : Objects.ArrayCallback.Invocation) (h : TypedCallback.Memory) :
    effect (respond fn call) h = invoke fn h call := by
  rw [respond,Flow.Linear.test,invoke]
  apply Flow.Linear.continue_eq; intro
  cases call.args with
  | nil => rfl
  | cons v _ =>
    cases v with
    | primitive d => dsimp only; cases fn.answer d <;> rfl
    | object | symbol => rfl

abbrev Action := TypedSpeciesComposition.Output.Action Body
abbrev vm := TypedSpeciesComposition.Output.stack respond

def gather (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (m : Method) (fn : Body) : Action Column :=
  TypedSpeciesComposition.Output.emit a k f le mem m fn (plan a m fn)

theorem gather_iff (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (gather a k f le mem m fn) (h,u) xs (t,z) ↔
      Collected a m fn k f le mem xs ∧ h = t ∧ u = z := by
  have old := TypedCallbackComposition.supported (p := a.base)
    ready false (TypedSpecies.constant m .undef)
  have ok : Flow.Callback.Typed.Supports respond fn
      (TypedCallbackComposition.read a.base k f le mem) (plan a m fn) :=
    ⟨old.receiver,respond_eq fn⟩
  exact TypedSpeciesComposition.Output.emit_iff ok rfl

def direct {A : Type} (x : Code A) : Action A := Flow.Linear.Pair.left x

theorem direct_iff {A : Type} {x : Code A} {v : A} :
    Flow.Runs vm (direct x) (h,u) v (t,z) ↔ Flow.Runs machine x h v t ∧ u = z := by
  rw [direct,Flow.Linear.Pair.left_iff,Flow.Linear.runs_iff]

end JsProof.Test262.TypedSpeciesCountComposition
