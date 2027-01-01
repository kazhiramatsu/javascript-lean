import FlowClassBindingsQuery
import Test262ClassBindingsAssertions

/-! Execute each post-class action. Record both sides of an assertion
    before interpreting the log. The old relational semantics requires
    equality in V. The executable checker additionally restricts the kinds
    that may be compared. The latter guarantee is proved separately. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

def post : Post → Task (Option Observation)
  | .alias x e =>
    (term e).bind fun v => (assign x v).bind fun _ => .done none
  | .write x v => (assign x (.scalar v)).bind fun _ => .done none
  | .call path => (call path).bind fun
    | .value _ => .done none
    | _ => .blocked "uncaught exception"
  | .same left right =>
    (query left).bind fun a => (query right).bind fun b => .done (some (.same a b))
  | .throws path => (call path).bind fun
    | .typeError => .done (some .typeError)
    | _ => .blocked "expected TypeError"

def Diagonal : Observation → Prop
  | .same a b => a = b
  | _ => True

def Matches : Option Observation → Prop
  | none => True
  | some event => Diagonal event

theorem post_iff {s op event t} :
    Runs machine (post op) s event t ∧ Matches event ↔ Observed s op ⟨t,event⟩ := by
  constructor
  · rintro ⟨ran,ok⟩
    cases op with
    | alias =>
      obtain ⟨v,_,one,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨got,rfl⟩ := (term_iff _).mp one
      obtain ⟨⟨⟩,_,put,last⟩ := Runs.bind_iff.mp rest
      cases last
      exact .alias got (assign_iff.mp put)
    | write =>
      obtain ⟨⟨⟩,_,put,last⟩ := Runs.bind_iff.mp ran
      cases last
      exact .write (assign_iff.mp put)
    | call =>
      obtain ⟨a,_,one,last⟩ := Runs.bind_iff.mp ran
      cases a <;> cases last
      exact .call ((call_path_iff _).mp one)
    | same =>
      obtain ⟨a,_,one,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨left,rfl⟩ := (query_iff _).mp one
      obtain ⟨b,_,two,last⟩ := Runs.bind_iff.mp rest
      obtain ⟨right,rfl⟩ := (query_iff _).mp two
      cases last
      change a = b at ok
      cases ok
      exact .same left right
    | throws =>
      obtain ⟨a,_,one,last⟩ := Runs.bind_iff.mp ran
      cases a <;> cases last
      obtain ⟨_,_,target,name,ready,rfl⟩ := origin (Flow.VM.execution_iff.mpr one)
      exact .throws ((call_path_iff _).mp one) target name ready
  · intro ok
    cases ok with
    | alias read put =>
      exact ⟨Runs.bind_iff.mpr ⟨_,_,(term_iff _).mpr ⟨read,rfl⟩,
        Runs.bind_iff.mpr ⟨_,_,assign_iff.mpr put,.done⟩⟩,trivial⟩
    | write put => exact ⟨Runs.bind_iff.mpr ⟨_,_,assign_iff.mpr put,.done⟩,trivial⟩
    | call one => exact ⟨Runs.bind_iff.mpr ⟨_,_,(call_path_iff _).mpr one,.done⟩,trivial⟩
    | same left right =>
      exact ⟨Runs.bind_iff.mpr ⟨_,_,(query_iff _).mpr ⟨left,rfl⟩,
        Runs.bind_iff.mpr ⟨_,_,(query_iff _).mpr ⟨right,rfl⟩,.done⟩⟩,rfl⟩
    | throws one _ _ _ =>
      exact ⟨Runs.bind_iff.mpr ⟨_,_,(call_path_iff _).mpr one,.done⟩,trivial⟩

end JsProof.Test262.ClassBindings.BindingFlow
