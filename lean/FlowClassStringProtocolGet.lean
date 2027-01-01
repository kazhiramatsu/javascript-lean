import FlowClassStringPlanTrace
import ObjectStringDispatch

/-! The symbol lookup distinguishes primitive GetV from ordinary
    object lookup. A missing method requests fallback. Returning
    undefined from a callable is instead an actual result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.StringProtocol
open Objects
open Objects.Strings.Protocol (Edition Input Ops)
open Values (Text)
open Linear (effect sequence machine emit effect_of_implements)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S : Type}

abbrev Request (S : Type) := Code S Empty Empty (Option Objects.Value)

structure Methods (S : Type) where
  strings : StringPlan.Methods S
  primitive : Objects.Value → Objects.Key → Code S Empty Empty Objects.Value

structure Models (m : Methods S) (ops : Ops S) : Prop where
  methods : StringPlan.Models m.strings ops.strings
  primitive : ∀ v k, Implements machine (m.primitive v k) (fun h => ops.primitiveGet h v k)

variable {m : Methods S} {ops : Ops S}

def getV (m : Methods S) (ops : Ops S) (a : Input) :=
  let k := Strings.Protocol.key ops a
  match a.pattern with
  | .object i => m.strings.conversion.get i k
  | v => m.primitive v k

theorem getV_iff (ok : Models m ops) (a) :
    Implements machine (getV m ops a) (fun h => Strings.Protocol.getV ops h a) := by
  intro h result t
  dsimp only [getV,Strings.Protocol.getV]
  cases a.pattern with
  | object => exact ok.methods.convert.get _ _
  | _ => exact ok.primitive _ _

def invoke (m : Methods S) (a : Input) (f : Objects.Value) : Request S :=
  if Strings.nullish f then .done (.normal none)
  else .read fun h =>
    if m.strings.conversion.callable h f then
      Coercion.transform (m.strings.conversion.call f a.pattern a.actuals) (Outcome.map some)
    else .done .typeError

theorem invoke_iff (ok : Models m ops) (a f) :
    Implements machine (invoke m a f) (Strings.Protocol.invoke ops a f) := by
  intro h result t
  rw [invoke,Strings.Protocol.invoke]
  cases Strings.nullish f
  · rw [ite_eq_right (by decide),ite_eq_right (by decide),Runs.read_iff,ok.methods.convert.callable]
    cases ops.strings.conversion.callable h f
    · exact Implements.done _
    exact ObjectEffect.map (ok.methods.convert.call f a.pattern a.actuals) (Outcome.map some)
  · exact Implements.done _

def fetch (m : Methods S) (ops : Ops S) (a : Input) : Request S :=
  next (getV m ops a) (invoke m a)

theorem fetch_iff (ok : Models m ops) (a) :
    Implements machine (fetch m ops a) (Strings.Protocol.fetch ops a) :=
  chain (getV_iff ok a) (g := Strings.Protocol.invoke ops a) (invoke_iff ok a)

end JsProof.Flow.StringProtocol
