import FlowClassScriptFunctionFrame
import FlowClassRegExpModifierCreate
import FlowLinearIsolate
import Test262RegExpStatement

/-! Ordinary functions reserve the function first. Default classes reserve
    the prototype first. These identities and the retained slots are visible. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)

def makePair (name : String) (ordinary : Bool) : Code (ObjectId × ObjectId) :=
  .read fun h =>
    let next := h.nodes.length + 1
    if ordinary then
      (allocate (ctor name true next)).bind fun f =>
        (allocate (base f)).bind fun p => .done (f,p)
    else
      (allocate (base next)).bind fun p =>
        (allocate (ctor name false p)).bind fun f => .done (f,p)

theorem pair_effect (h name ordinary) :
    effect (makePair name ordinary) h =
      some (((pair h name ordinary).1,(pair h name ordinary).2.1),(pair h name ordinary).2.2) := by
  cases ordinary <;> rfl

theorem identities {name ordinary h f p t} :
    Runs machine (makePair name ordinary) h (f,p) t ↔ pair h name ordinary = (f,p,t) := by
  rw [Flow.Linear.runs_iff,pair_effect]
  cases pair h name ordinary with
  | mk i rest =>
    cases rest
    constructor <;> intro eq <;> cases eq <;> rfl

theorem linked_pair {name ordinary h f p t}
    (ok : Runs machine (makePair name ordinary) h (f,p) t) : Pair h name ordinary f p t := by
  have known := linked h name ordinary
  rw [identities.mp ok] at known
  exact known

theorem allocations {h : World} {f p t}
    (ok : Runs machine (makePair name ordinary) h (f,p) t) :
    t.nodes.length = h.nodes.length + 2 := by
  have grow : (pair h name ordinary).2.2.nodes.length = h.nodes.length + 2 := by
    cases ordinary <;> simp only [pair,Heap.allocate,List.length_append,List.length_singleton,
      Bool.false_eq_true,ite_false,ite_true] <;> rfl
  rw [identities.mp ok] at grow
  exact grow

end JsProof.Test262.RegExpStatement.StatementFlow
