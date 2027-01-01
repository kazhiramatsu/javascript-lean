import FlowClassWithEntry
import FlowClassWithTrace
import FlowClassWithVerify

/-! The outer script requires normal completion. An assertion of an
    exception catches only its enclosed block and the required fault kind. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def inspectValue (a : Inspect) : Built (inspect a) := by
  cases a with
  | atom a => exact operand [] false a
  | field x k =>
    apply (inspectAt fun s => s.idOf x).follow
    intro i
    exact access i (key k)
  | absent x k =>
    apply (inspectAt fun s => s.idOf x).follow
    intro i
    apply (inspectAt fun s => s.ordinary i).follow
    intro o
    apply (require (o.own k).isNone).follow
    intro _
    exact result Objects.Value.undef

def compare (x : String) (vs : List Values.Text) : Built (compareLog x vs) := by
  apply read.follow
  intro s
  apply (require (decide (s.helper = Helpers.logging))).follow
  intro _
  apply (requireSome (s.idOf x)).follow
  intro id
  apply (requireSome (find id s.logs)).follow
  intro actual
  apply (require (decide (actual = vs))).follow
  intro _
  exact record (.compare actual)

def instruction (c : Command) : Built (command c) := by
  cases c with
  | declare xs init => exact changed (declare xs init) (declare_effect xs init)
  | assign x a =>
    apply (operand [] false a).follow
    intro v
    exact assignment x v
  | revoke x => exact changed (revoke x) (revoke_effect x)
  | block b => exact nested b
  | raises k b => exact catchAt k (nested b)
  | define x k d => exact changed (define x k d) (define_effect x k d)
  | install x nest g => exact changed (install x nest g) (install_effect x nest g)
  | mask x v => exact changed (mask x v) (mask_effect x v)
  | changeMask x k a => exact changed (changeMask x k a) (change_effect x k a)
  | prevent x => exact changed (prevent x) (prevent_effect x)
  | same a b =>
    apply (inspectValue a).follow
    intro v
    apply (operand [] false b).follow
    intro w
    exact equality v w
  | compare x vs => exact compare x vs
  | verify x k d => exact changed (descriptor x k d) (descriptor_effect x k d)

def successful (c : Command) : Code Unit :=
  (instruction c).code.bind fun
  | .normal () => .done ()
  | .abrupt _ => .blocked "uncaught completion"

theorem successful_iff {c s t} : Flow.Runs machine (successful c) s () t ↔ Step s c t := by
  rw [successful,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨status,u,ran,done⟩
    cases status with
    | normal v =>
      cases v
      cases done
      exact .done ((instruction c).trace.mp (Flow.VM.execution_iff.mpr ran))
    | abrupt => cases done
  · intro ok
    cases ok with
    | done ran =>
      exact ⟨.normal (),_,Flow.VM.execution_iff.mp ((instruction c).trace.mpr ran),.done⟩

end JsProof.Test262.ProxyWith.ScopeFlow
