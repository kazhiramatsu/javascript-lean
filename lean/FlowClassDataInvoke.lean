import FlowClassDataReflect

/-! Evaluate the target and arguments once, in order, threading every
    change before dispatch. Normal-only contexts check the post-call heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12500
namespace JsProof.Test262.ReflectData.DataFlow
open Objects
open Objects.Reflection (Action Method)
open DescriptorScripts (State Store V)
open Descriptors.ApplyFlow (value value_effect)
open Flow.Linear (effect sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Commands (receipt)

def arguments : List DataTerm → Code (List V)
  | [] => .done []
  | a::as => (Descriptors.ApplyFlow.value a).bind fun v =>
    (arguments as).bind fun vs => .done (v :: vs)

theorem args_effect (args h) : effect (arguments args) h = evaluate h args := by
  induction args generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [arguments,sequence,value_effect,evaluate]
    cases DescriptorScripts.checkValue h x with
    | none => rfl
    | some val =>
      obtain ⟨v,s⟩ := val
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,ih]
      rfl

def request (m : Method) (args : List DataTerm) : Code V :=
  (arguments args).bind fun
  | [] => .blocked "missing Reflect target"
  | v::vs => (call m v vs).bind fun
    | .normal out => .read fun t => insist (!t.extra.invalid) (.done out)
    | _ => .blocked "expected a normal result"

theorem request_effect (m args h) : effect (request m args) h = invoke h m args := by
  rw [request,sequence,args_effect,invoke]
  cases evaluate h args with
  | none => rfl
  | some p =>
    obtain ⟨xs,s⟩ := p
    cases xs with
    | nil => rfl
    | cons x xs =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,call_effect]
      cases Reflection.run ops s m x xs with
      | none => rfl
      | some p =>
        obtain ⟨out,t⟩ := p
        cases out with
        | normal =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [effect]
          cases t.extra.invalid <;> rfl
        | _ => rfl

theorem request_iff {h m args v t} :
    Flow.Runs machine (request m args) h v t ↔ Invoked h m args (v,t) := by
  rw [Flow.Linear.runs_iff,request_effect,invoke_iff]

end JsProof.Test262.ReflectData.DataFlow
