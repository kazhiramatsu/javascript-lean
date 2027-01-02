import FlowClassRegExpLineEval
import FlowClassRegExpCatch
import Test262RegExpLine

/-! The assert.throws case allocates its thunk before direct eval.
    A catch clause checks the chain, whereas assert.throws checks
    identity of the actual inherited constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLine.EvalFlow
open Objects
open PrimitiveHome (key)
open RegExpIterator (functionPrototype)
open RegExpInvalid (syntaxCtor syntaxPrototype syntaxName syntaxPath)
open RegExpMatch.AccessFlow (path path_effect check_effect checked resolves)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V allocate)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open Values (Text)

def prepare : Route → Code Unit
  | .throws =>
    (RegExpMatch.AccessFlow.check syntaxName).bind fun _ =>
    (allocate (proto functionPrototype)).bind fun _ => RegExpMatch.AccessFlow.check evalName
  | .catches _ => RegExpMatch.AccessFlow.check evalName

theorem prepare_effect (r) : effect (prepare r) initial = some ((),before r) := by
  obtain ⟨entry,read⟩ := prepared r
  cases r with
  | catches b =>
    change evalName.Read initial at read
    rw [prepare,check_effect,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr read)]
    rfl
  | throws =>
    rw [prepare,(check_effect ..).thenDo,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr entry.1)]
    change effect (RegExpMatch.AccessFlow.check evalName) (before .throws) = _
    rw [check_effect,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr read)]

def observe (r : Route) : Objects.Completion V → Code Unit
  | .throwValue (.object i) =>
    match r with
    | .catches b =>
      (path syntaxPath).bind fun _ =>
        (Flow.PrototypeGraph.contains i syntaxPrototype).bind fun actual =>
          expectTrue (decide (actual = b))
    | .throws => RegExpMatch.AccessFlow.check ⟨i,key "constructor",.object syntaxCtor⟩
  | _ => .blocked "expected thrown object"

theorem observe_effect (r : Route) :
    Confirms (error r).2 (observe r (.throwValue (.object (error r).1))) (caught r) := by
  cases r with
  | throws =>
    have ok := observed (r := .throws) rfl
    change (RegExpMatch.Lookup.mk (error .throws).1 (key "constructor") (.object syntaxCtor)).Read
      (error .throws).2 at ok
    rw [Confirms,observe,check_effect,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr ok)]
    rfl
  | catches b =>
    have ok := (observed (r := .catches true) rfl).1
    have known : RegExpMatch.resolve (error (.catches b)).2 syntaxPath = true :=
      resolves.mpr ok
    rw [Confirms,observe,(path_effect ..).thenDo,ite_eq_left known,
      sequence,Flow.PrototypeGraph.contains_effect]
    have success : Lineage.contains (error (.catches b)).2 (error (.catches b)).1
      syntaxPrototype = some true := rfl
    rw [success]
    cases b <;> rfl

end JsProof.Test262.RegExpLine.EvalFlow
