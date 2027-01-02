import FlowStrictCallerAccess

/-!
Only the abrupt part of a function, immediate call or constructor
boundary belongs to this profile. No wrapper catches the exception.
Dynamic code must be terminal. Its actual tokens select the global
callee, independently of whether the inner body inherits strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StrictCallerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key Heap ObjectId)
open Values (Text)
open GeneratorMeta (V key)
open FunctionAccess (Store Layout Log invoke realm readEvent receiver)
open StrictCaller (Operation Field Compiled Propagates)
variable {h t : Store} {k : Key} {literal : Bool} {op : Operation} {dynamic : Bool}
  {frames : List StrictCaller.Frame} {name : String} {p : StrictCaller.Program}
variable {child : Action} {reply : Reply} {field : Field}

def unwind (child : Action) : Action :=
  Flow.ObjectEffect.next child fun _ => .blocked "expected abrupt return"

theorem unwind_iff : Trace (unwind child) h .typeError t ↔ Trace child h .typeError t := by
  rw [Trace,trace_iff,unwind,Flow.ObjectEffect.next,sequence,Trace,trace_iff]
  cases effect child h with
  | none => rfl
  | some pair =>
    obtain ⟨v,u⟩ := pair
    cases v <;> first | rfl | constructor <;> intro bad <;> cases bad

def compiled (name : String) (kind : Compiled) (src : Text) (child : Action) : Action :=
  fetch (ForwardReceiver.inner src) fun code =>
    insist (!src.contains 47) <| insist (decide (code = kind.code name)) <| unwind child

theorem compiled_iff {kind src} :
    Trace (compiled name kind src child) h .typeError t ↔
      Compiled.parsed kind src name = true ∧ Trace child h .typeError t := by
  rw [compiled,Compiled.parsed]
  cases ForwardReceiver.inner src with
  | none =>
    rw [Trace,trace_iff]
    exact ⟨(fun no => nomatch no),(fun no => nomatch no.1)⟩
  | some code =>
    dsimp only [fetch]
    cases (!src.contains 47) <;> cases decide (code = kind.code name)
    · exact ⟨(fun no => nomatch trace_iff.mp no),(fun no => nomatch no.1)⟩
    · exact ⟨(fun no => nomatch trace_iff.mp no),(fun no => nomatch no.1)⟩
    · exact ⟨(fun no => nomatch trace_iff.mp no),(fun no => nomatch no.1)⟩
    · exact unwind_iff.trans ⟨fun r => ⟨rfl,r⟩,And.right⟩

def route (name : String) (child : Action) : List StrictCaller.Frame → Action
  | [] => child
  | .dynamic kind src :: more =>
    insist more.isEmpty (compiled name kind src child)
  | .accessor _ k lit none .read :: more =>
    resumeAccess (.string k) lit .read (route name child more)
  | .accessor _ k lit (some _) (.write n) :: more =>
    resumeAccess (.string k) lit (.write n) (route name child more)
  | .accessor .. :: _ => .blocked "accessor parameter mismatch"
  | _ :: more => unwind (route name child more)

theorem route_iff :
    Trace (route name child frames) h .typeError t ↔
      StrictCaller.eligible name frames = true ∧ Trace child h .typeError t := by
  induction frames with
  | nil => exact ⟨fun ok => ⟨rfl,ok⟩,And.right⟩
  | cons frame tail ih =>
    cases frame with
    | named | immediate | constructed => exact unwind_iff.trans ih
    | dynamic kind src =>
      cases tail with
      | nil => exact compiled_iff
      | cons => exact ⟨(fun no => nomatch trace_iff.mp no),(fun no => nomatch no.1)⟩
    | accessor who k lit arg op =>
      cases arg <;> cases op <;>
        first | exact resume_iff.trans ih
              | exact ⟨(fun no => nomatch trace_iff.mp no),(fun no => nomatch no.1)⟩

theorem propagated (ok : Trace (route name child frames) h .typeError t) :
    Propagates name frames ∧ Trace child h .typeError t := by
  obtain ⟨allowed,thrown⟩ := route_iff.mp ok
  exact ⟨StrictCaller.propagate name allowed,thrown⟩

end JsProof.Test262.StrictCallerComposition
