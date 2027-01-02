import FlowClassStringCreationArguments

/-! Resolve the current global String binding before the argument expression. The call and construct paths use the same arguments and the same heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCreation.CreationFlow
open Objects
open Flow.Linear (effect sequence machine fetch insist effect_of_implements)
open Flow.Linear.Gate (receiving allow given found)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open PrimitiveHome (key)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires primitive primitive_effect
  allocate object get get_effect)
open StringCalls.ArgumentFlow (methods models input input_effect)
open Objects.Strings.Creation (Input)
open Values (Text Datum)

open Flow.UnicodeSchedule (createString creation_iff)

def call (x : Invocation) : OutcomeCode V :=
  (get 36 (key "String")).bind fun
  | .normal (.object i) => insist (decide (i = 35)) <|
      (prepare x.input).bind fun a => createString fire methods realm x.construct a
  | _ => .blocked "String is unavailable"

theorem call_iff {x h out t} :
    Flow.Runs machine (call x) h out t ↔ Invoked h x (out,t) := by
  rw [call,Flow.Linear.joined]
  constructor
  · rintro ⟨reply,s,look,next⟩
    rw [get_effect] at look
    cases reply with
    | normal v =>
      cases v with
      | object i =>
        dsimp only [insist] at next
        by_cases id : i = 35
        · cases id
          rw [ite_eq_left (decide_eq_true rfl)] at next
          obtain ⟨a,u,arg,result⟩ := Flow.Linear.joined.mp next
          rw [argument_effect] at arg
          exact ⟨s,a,u,StringScripts.lookup_iff.mp look,arg,
            (creation_iff (r := realm) fires models).mp result⟩
        rw [ite_eq_right (by rw [decide_eq_false id];decide)] at next
        cases next
      | _ => cases next
    | _ => cases next
  rintro ⟨s,a,u,read,arg,result⟩
  refine ⟨.normal (.object 35),s,?_,?_⟩
  · rw [get_effect]; exact StringScripts.lookup_iff.mpr read
  apply Flow.Linear.joined.mpr
  refine ⟨a,u,?_,(creation_iff (r := realm) fires models).mpr result⟩
  rw [argument_effect]
  exact arg

theorem new_symbol (description : Option Text) :
    Flow.Runs machine (call ⟨true,.symbol description⟩) initial .typeError
      {initial with extra.issued := initial.extra.issued+1} :=
  call_iff.mpr (symbol_type_error description)

end JsProof.Test262.StringCreation.CreationFlow
