import FlowClassRegExpSharedObserve
import FlowClassRegExpCursorSetup
import Test262RegExpClosureBody

/-! Resolve the actual receiver and formal arguments in the caller's frame. Ordinary property loads preserve the base reference and run in the live script heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

def value (a : Activation) : Term → Code V
  | .datum d => .done (.primitive d)
  | .variableName name => .read fun h => fetch (localVar h name) .done
  | .receiver => .done a.self
  | .argument n => .done (formal a.args n)
  | .property b k => .read fun h => fetch (b.id a h) fun i => load i k
  | .symbol => StringScripts.StringFlow.issue
  | .empty => StringScripts.StringFlow.object (proto 0)
  | .index d => StringScripts.StringFlow.object
      (proto 0 [(RegExpUnit.indexKey,.fresh (.primitive d))])

theorem value_effect (a x h) : effect (value a x) h = term a h x := by
  cases x with
  | variableName name =>
    rw [value,effect,term]
    apply Reads.visit
    intro
    rfl
  | property b k =>
    rw [value,effect,term]
    apply Reads.visit
    intro i
    exact load_effect i k h
  | _ => rfl

def updateLocal (name : String) (v : V) : OutcomeCode V :=
  .read fun h => .write (write h name v) (.done (.normal .undef))

def bump (name : String) : OutcomeCode V := .read fun h =>
  fetch (localVar h name) fun
  | .primitive (.number v) =>
    match ArraySearch.truncate v with
    | .natural n => insist (decide (v = .ofNat n ∧ n < ArraySearch.limit))
        (updateLocal name (.primitive (.number (.ofNat (n+1)))))
    | _ => .blocked "counter not finite and nonnegative"
  | _ => .blocked "counter not numeric"

theorem bump_effect (name h) :
    effect (bump name) h = (do return unit (← increment h name)) := by
  rw [bump,effect,increment]
  cases localVar h name with
  | none => rfl
  | some v =>
    rcases v with (_|_|_|n|_|_)|_|_ <;> try rfl
    rename_i n
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases ArraySearch.truncate n with
    | natural i =>
      dsimp only
      by_cases ok : n = .ofNat i ∧ i < ArraySearch.limit
      · rw [decide_eq_true ok,ite_eq_left ok]
        rfl
      rw [decide_eq_false ok,ite_eq_right ok]
      rfl
    | _ => rfl

end JsProof.Test262.RegExpClosures.ClosureFlow
